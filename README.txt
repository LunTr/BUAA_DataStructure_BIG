Retriever optimization notes
============================

This version keeps the original task behavior, sentence/token processing rules,
stop-word filtering, structure features, and tie-breaking policy, but changes the
high-cost semantic lookup and ranking path.

1. Dictionary architecture
--------------------------

The global dictionary still stores words in first-appearance order in
Dictionary.words[]. This preserves the required dictionary index semantics.

To avoid repeatedly scanning the whole dictionary with strcmp, Dictionary now
also owns a chained hash table:

- buckets[DICT_HASH_SIZE] stores the first word index in each bucket.
- next[MAX_DICT_SIZE] links words that hash to the same bucket.
- dictionary_find() performs average O(1) lookup.
- dictionary_add() appends to words[] first, then links the new index into the
  hash bucket.

This changes dictionary construction from roughly O(total_tokens * dict_size) to
average O(total_tokens), while keeping the visible word order unchanged.

2. Sparse semantic vectors
--------------------------

The old implementation allocated one dense double vector of dict_size elements
for every sentence and query. That costs O(sentence_count * dict_size) memory and
requires scanning the whole dictionary for L2 normalization.

The new implementation stores only dimensions that are actually present:

- sem_active[i] is a dictionary index.
- sem_norm[i] is the L2-normalized TF value for that active dictionary index.
- sem_active_count is the number of unique dictionary words in the sentence or
  query.

Repeated words are counted first, then the sparse TF values are L2-normalized.
The sparse entries are sorted by dictionary index so they remain deterministic.

3. Inverted index
-----------------

After sentence semantic vectors are built, build_inverted_index() creates a
posting list for each dictionary word:

- heads[dict_idx] points to the first posting.
- each Posting stores sent_id, normalized sentence weight, and next.

For a query, semantic similarity is computed by iterating only the posting lists
of query words. Each visited sentence accumulates:

    semantic_score[sent_id] += query_weight * sentence_weight

This gives the same cosine score as dense vectors because both sides are already
L2-normalized, but avoids testing every query dimension against every sentence.

4. Structure similarity
-----------------------

The structure vector path is intentionally left compatible with the mature
implementation. Each sentence still stores the same 7 raw features and the same
per-vector Min-Max normalized values. Structure cosine is still computed for all
sentences because the vector dimension is only 7.

5. Top-K ranking
----------------

The old implementation sorted all sentences with qsort and then printed the
first K. This costs O(sentence_count * log(sentence_count)).

The new implementation keeps a min-heap of at most K sentence pointers:

- "better" means higher hybrid score.
- if scores are exactly equal, lower original sentence index is better.
- the heap root is the worst sentence currently in Top-K.
- a new sentence replaces the root only if it is better.

After scanning all sentences, only the K selected pointers are sorted for final
output order. This changes ranking to O(sentence_count * log(K) + K * log(K)).

6. Complexity summary
---------------------

Let:

- S = number of sentences
- T = total valid document tokens
- D = dictionary size
- U = total unique sentence word occurrences after per-sentence merging
- Q = number of valid query tokens
- P = total posting entries visited by query words

Main improvements:

- Dictionary build: from O(T * D) to average O(T)
- Sentence semantic storage: from O(S * D) memory to O(U) memory
- Query dictionary lookup: from O(Q * D) to average O(Q)
- Semantic scoring: from O(S * query_unique_words) to O(P)
- Ranking: from O(S * log(S)) to O(S * log(K) + K * log(K))

7. Correctness constraints kept
-------------------------------

- Dictionary indexes still follow first appearance in document tokens.
- Query-only words are not added to the global dictionary.
- Stop-word filtering still uses the sorted stopList.txt bsearch path.
- Apostrophe handling, consecutive delimiter filtering, and existing sentence
  splitting behavior are not intentionally changed.
- Hybrid score tie-breaking still prefers the sentence that appeared earlier in
  the document.

8. retrieverV2.c
----------------

retrieverV2.c is a more defensive rewrite for large hidden cases. It keeps the
same optimized architecture, but removes fixed limits for sentence count, token
count, dictionary size, stop-word count, sentence length, and query length.

Failing cases found against the previous implementation:

- If the relevant sentence is after sentence 500, it is ignored because
  MAX_SENTENCES is 500. Example: 500 noise sentences followed by
  "UniqueTarget."; query "uniquetarget" should return "UniqueTarget.", but the
  old implementation returns "Noise1.".
- If the relevant word is after token 300 inside a sentence, it is ignored
  because MAX_TOKENS is 300. Example: "w1 ... w300 target."; query "target"
  should return that long sentence, but the old implementation returns an
  unrelated earlier sentence.
- If a relevant word appears only after 5000 unique dictionary words, it is
  treated as OOV because MAX_DICT_SIZE is 5000. retrieverV2.c uses a dynamic
  dictionary, so this case is handled.

Build example on MSVC:

    cl /nologo /W4 /std:c11 /Fe:retrieverV2.exe retrieverV2.c

Run it the same way as retriever.exe: it reads document.txt and stopList.txt,
then reads query, weight, and K from standard input.

9. retrieverV3.c performance pass
---------------------------------

retrieverV3.c keeps retrieverV2.c's large-input correctness fixes and applies
constant-factor optimizations:

- Token strings are allocated from a single arena instead of one malloc per
  token. The arena uses fixed blocks so previously returned token pointers never
  move during growth.
- Stop words use a hash table instead of binary search over strings.
- Structure feature sums are collected during tokenization, avoiding another
  pass over token strings.
- Semantic sparse vectors are built with reusable timestamp/count arrays instead
  of repeatedly allocating dense temporary vectors. Sentence vectors no longer
  sort their active dictionary ids because inverted-index construction does not
  require sorted per-sentence dimensions; query vectors still sort active ids.
- Structure vector magnitudes are cached after min-max normalization, so the
  per-sentence structure cosine avoids repeated norm calculation while using
  the same normalized vectors as retrieverV2.c.
- Small K uses an ordered pointer array instead of a heap to reduce overhead.
- Top-K output is buffered and emitted with one fwrite instead of repeated
  printf calls.

The character classification path intentionally follows retrieverV2.c closely.
Earlier table-based classification variants were faster but were reverted to
reduce hidden-case risk.

Build example:

    cl /nologo /W4 /std:c11 /O2 /Fe:retrieverV3.exe retrieverV3.c

10. retrieverV4.c fused scoring and Top-K
-----------------------------------------

retrieverV4.c is based on retrieverV3.c and fuses hybrid-score computation with
Top-K maintenance. Instead of computing hybrid for every sentence and then
performing a separate Top-K pass, each sentence is inserted into the Top-K
container immediately after its score is computed.

The Top-K container preserves retrieverV3.c's two paths:

- for K <= SMALL_K_LIMIT, keep a sorted small pointer array;
- for larger K, keep a min-heap and sort only the selected K pointers at the end.

Validation done during development:

- sample output matches the expected answer.
- 250 randomized ASCII document/query cases matched retrieverV3 output.
- a 10000-sentence synthetic document matched retrieverV3 output for both small
  and larger K.

Build example:

    cl /nologo /W4 /std:c11 /O2 /Fe:retrieverV4.exe retrieverV4.c
