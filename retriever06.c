#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    char **keys;
    int *lens;
    int *values;
    size_t cap;
    size_t size;
    int heap;
} HashMap;

typedef struct {
    int id;
    int cnt;
} Term;

typedef struct {
    Term *data;
    int size;
    int cap;
} TermVec;

typedef struct {
    char *text;
    size_t text_len;
    Term *terms;
    int nnz;
    double sem_norm;
    double st[7];
    double st_norm;
    double score;
    int index;
} Sentence;

typedef struct {
    Sentence *data;
    int size;
    int cap;
} SentenceVec;

#define STATIC_STOP_CAP 2048
#define STATIC_DICT_CAP 1024

static char *g_stop_keys[STATIC_STOP_CAP];
static int g_stop_lens[STATIC_STOP_CAP];
static int g_stop_values[STATIC_STOP_CAP];
static char *g_dict_keys[STATIC_DICT_CAP];
static int g_dict_lens[STATIC_DICT_CAP];
static int g_dict_values[STATIC_DICT_CAP];

static void die(const char *msg) {
    fputs(msg, stderr);
    fputc('\n', stderr);
    exit(1);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) die("memory allocation failed");
    return p;
}

static void *xrealloc(void *ptr, size_t n) {
    void *p = realloc(ptr, n ? n : 1);
    if (!p) die("memory allocation failed");
    return p;
}

static char *xstrndup_local(const char *s, size_t len) {
    char *p = (char *)xmalloc(len + 1);
    memcpy(p, s, len);
    p[len] = '\0';
    return p;
}

#define FNV_OFFSET 1469598103934665603ull
#define FNV_PRIME 1099511628211ull

static unsigned long long hash_step(unsigned long long h, unsigned char c) {
    h ^= c;
    h *= FNV_PRIME;
    return h;
}

static unsigned long long hash_bytes(const char *s, size_t len) {
    unsigned long long h = FNV_OFFSET;
    size_t i;
    for (i = 0; i < len; ++i) {
        h = hash_step(h, (unsigned char)s[i]);
    }
    return h;
}

static int fast_isspace(unsigned char c) {
    return c == ' ' || c == '\n' || c == '\r' || c == '\t' || c == '\v' || c == '\f';
}

static int fast_ispunct(unsigned char c) {
    return (c >= 33 && c <= 47) || (c >= 58 && c <= 64) ||
           (c >= 91 && c <= 96) || (c >= 123 && c <= 126);
}

static int fast_isupper(unsigned char c) {
    return c >= 'A' && c <= 'Z';
}

static int fast_isdigit(unsigned char c) {
    return c >= '0' && c <= '9';
}

static char fast_tolower(unsigned char c) {
    return (c >= 'A' && c <= 'Z') ? (char)(c + ('a' - 'A')) : (char)c;
}

static int fast_isvowel_lower(char c) {
    return c == 'a' || c == 'e' || c == 'i' || c == 'o' || c == 'u';
}

static size_t next_pow2(size_t x) {
    size_t p = 16;
    while (p < x) p <<= 1;
    return p;
}

static void map_use_static(HashMap *m, char **keys, int *lens, int *values, size_t cap) {
    m->keys = keys;
    m->lens = lens;
    m->values = values;
    m->cap = cap;
    m->size = 0;
    m->heap = 0;
}

static void map_rehash(HashMap *m, size_t new_cap) {
    char **old_keys = m->keys;
    int *old_lens = m->lens;
    int *old_values = m->values;
    size_t old_cap = m->cap;
    int old_heap = m->heap;
    size_t i;

    m->cap = next_pow2(new_cap);
    m->size = 0;
    m->heap = 1;
    m->keys = (char **)calloc(m->cap, sizeof(char *));
    m->lens = (int *)xmalloc(m->cap * sizeof(int));
    m->values = (int *)xmalloc(m->cap * sizeof(int));
    if (!m->keys) die("memory allocation failed");

    for (i = 0; i < old_cap; ++i) {
        if (old_keys[i]) {
            unsigned long long h = hash_bytes(old_keys[i], (size_t)old_lens[i]);
            size_t pos = (size_t)h & (m->cap - 1);
            while (m->keys[pos]) pos = (pos + 1) & (m->cap - 1);
            m->keys[pos] = old_keys[i];
            m->lens[pos] = old_lens[i];
            m->values[pos] = old_values[i];
            ++m->size;
        }
    }
    if (old_heap) {
        free(old_keys);
        free(old_lens);
        free(old_values);
    }
}

static int map_get_len_hash(const HashMap *m, const char *key, size_t len, unsigned long long h) {
    size_t pos;
    if (!m->cap) return -1;
    pos = (size_t)h & (m->cap - 1);
    while (m->keys[pos]) {
        if (m->lens[pos] == (int)len && memcmp(m->keys[pos], key, len) == 0) return m->values[pos];
        pos = (pos + 1) & (m->cap - 1);
    }
    return -1;
}

static void map_put_len_hash(HashMap *m, char *key, size_t len, int value, unsigned long long h) {
    size_t pos;
    if ((m->size + 1) * 10 >= m->cap * 7) map_rehash(m, m->cap << 1);
    pos = (size_t)h & (m->cap - 1);
    while (m->keys[pos]) {
        if (m->lens[pos] == (int)len && memcmp(m->keys[pos], key, len) == 0) {
            m->values[pos] = value;
            return;
        }
        pos = (pos + 1) & (m->cap - 1);
    }
    m->keys[pos] = key;
    m->lens[pos] = (int)len;
    m->values[pos] = value;
    ++m->size;
}

static int map_get_or_add_len_hash(HashMap *m, const char *key, size_t len, unsigned long long h, int *inserted) {
    size_t pos;
    if ((m->size + 1) * 10 >= m->cap * 7) map_rehash(m, m->cap << 1);
    pos = (size_t)h & (m->cap - 1);
    while (m->keys[pos]) {
        if (m->lens[pos] == (int)len && memcmp(m->keys[pos], key, len) == 0) {
            *inserted = 0;
            return m->values[pos];
        }
        pos = (pos + 1) & (m->cap - 1);
    }
    *inserted = 1;
    return -(int)pos - 1;
}

static void map_fill_added_slot(HashMap *m, int encoded_slot, char *key, size_t len, int value) {
    size_t pos = (size_t)(-encoded_slot - 1);
    m->keys[pos] = key;
    m->lens[pos] = (int)len;
    m->values[pos] = value;
    ++m->size;
}

static void termvec_push(TermVec *v, int id, int cnt) {
    if (v->size == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (Term *)xrealloc(v->data, (size_t)v->cap * sizeof(Term));
    }
    v->data[v->size].id = id;
    v->data[v->size].cnt = cnt;
    ++v->size;
}

static void svec_push(SentenceVec *v, Sentence s) {
    if (v->size == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 16;
        v->data = (Sentence *)xrealloc(v->data, (size_t)v->cap * sizeof(Sentence));
    }
    v->data[v->size++] = s;
}

static FILE *open_read_file(const char *name) {
    static const char *prefixes[] = {"../", "../../", "../../../"};
    FILE *fp = fopen(name, "rb");
    size_t i;
    if (fp) return fp;
    for (i = 0; i < sizeof(prefixes) / sizeof(prefixes[0]); ++i) {
        char path[512];
        snprintf(path, sizeof(path), "%s%s", prefixes[i], name);
        fp = fopen(path, "rb");
        if (fp) return fp;
    }
    return NULL;
}

static char *read_file_all(const char *name, long *out_len) {
    FILE *fp = open_read_file(name);
    char *buf;
    long n;
    if (!fp) die("cannot open input file");
    if (fseek(fp, 0, SEEK_END) != 0) die("fseek failed");
    n = ftell(fp);
    if (n < 0) die("ftell failed");
    rewind(fp);
    buf = (char *)xmalloc((size_t)n + 1);
    if (n && fread(buf, 1, (size_t)n, fp) != (size_t)n) die("file read failed");
    buf[n] = '\0';
    fclose(fp);
    if (out_len) *out_len = n;
    return buf;
}

static char *read_line_stdin(void) {
    int c;
    size_t len = 0, cap = 128;
    char *s = (char *)xmalloc(cap);
    while ((c = getchar()) != EOF && c != '\n') {
        if (len + 1 >= cap) {
            cap <<= 1;
            s = (char *)xrealloc(s, cap);
        }
        s[len++] = (char)c;
    }
    if (len && s[len - 1] == '\r') --len;
    s[len] = '\0';
    return s;
}

static unsigned long long lower_ascii_hash_inplace(char *s, size_t len) {
    unsigned long long h = FNV_OFFSET;
    size_t i;
    for (i = 0; i < len; ++i) {
        char c = fast_tolower((unsigned char)s[i]);
        s[i] = c;
        h = hash_step(h, (unsigned char)c);
    }
    return h;
}

static void load_stop_words(HashMap *stop, char **stop_buf_holder) {
    long len = 0;
    char *buf = read_file_all("stopList.txt", &len);
    char *p = buf;
    map_use_static(stop, g_stop_keys, g_stop_lens, g_stop_values, STATIC_STOP_CAP);
    if (len >= 3 &&
        (unsigned char)buf[0] == 0xEF &&
        (unsigned char)buf[1] == 0xBB &&
        (unsigned char)buf[2] == 0xBF) {
        p = buf + 3;
    }
    while (*p) {
        char *line = p;
        char *end;
        while (*p && *p != '\n' && *p != '\r') ++p;
        end = p;
        while (*p == '\n' || *p == '\r') *p++ = '\0';
        while (line < end && fast_isspace((unsigned char)*line)) ++line;
        while (end > line && fast_isspace((unsigned char)end[-1])) --end;
        *end = '\0';
        if (*line) {
            size_t wlen = (size_t)(end - line);
            unsigned long long h = lower_ascii_hash_inplace(line, wlen);
            map_put_len_hash(stop, line, wlen, 1, h);
        }
    }
    *stop_buf_holder = buf;
}

static int is_word_delim(unsigned char c) {
    return fast_isspace(c) || (fast_ispunct(c) && c != '\'');
}

static int is_sentence_delim(char c) {
    return c == '.' || c == '?' || c == '!' || c == '\n';
}

static void ensure_marks(int **seen, int **pos, int *cap, int need) {
    int old_cap;
    if (need <= *cap) return;
    old_cap = *cap;
    *cap = *cap ? *cap : 16;
    while (*cap < need) *cap <<= 1;
    *seen = (int *)xrealloc(*seen, (size_t)(*cap) * sizeof(int));
    *pos = (int *)xrealloc(*pos, (size_t)(*cap) * sizeof(int));
    memset(*seen + old_cap, 0, (size_t)(*cap - old_cap) * sizeof(int));
    memset(*pos + old_cap, 0, (size_t)(*cap - old_cap) * sizeof(int));
}

static void minmax_normalize7(const double raw[7], double out[7], double *norm) {
    double mn = raw[0], mx = raw[0], sum = 0.0;
    int i;
    for (i = 1; i < 7; ++i) {
        if (raw[i] < mn) mn = raw[i];
        if (raw[i] > mx) mx = raw[i];
    }
    if (mx == mn) {
        for (i = 0; i < 7; ++i) out[i] = 0.0;
        *norm = 0.0;
        return;
    }
    for (i = 0; i < 7; ++i) {
        out[i] = (raw[i] - mn) / (mx - mn);
        sum += out[i] * out[i];
    }
    *norm = sum > 0.0 ? 1.0 / sqrt(sum) : 0.0;
}

static void parse_text_features(
    const char *text,
    size_t text_len,
    const HashMap *stop,
    HashMap *dict,
    int add_to_dict,
    int **seen,
    int **pos,
    int *mark_cap,
    int mark,
    int *dict_size,
    TermVec *terms,
    double st[7],
    double *st_norm,
    double *sem_norm
) {
    int nonspace = 0, punct = 0, upper = 0, digit = 0;
    int words = 0;
    double len_sum = 0.0, len_sq_sum = 0.0, vowel_rate_sum = 0.0;
    double raw[7], sem_sq = 0.0;
    char stack_tok[256];
    char *tok = stack_tok;
    size_t tok_cap = sizeof(stack_tok);
    size_t tok_len = 0;
    unsigned long long tok_hash = FNV_OFFSET;
    int tok_vowels = 0;
    size_t i;
    const char *p = text;
    const char *end_text = text + text_len;

    terms->data = NULL;
    terms->size = terms->cap = 0;

    while (1) {
        unsigned char c = 0;
        int id;
        if (p < end_text) c = (unsigned char)*p++;

        if (c) {
            if (!fast_isspace(c)) ++nonspace;
            if (fast_ispunct(c)) ++punct;
            if (fast_isupper(c)) ++upper;
            if (fast_isdigit(c)) ++digit;
        }

        if (!c || is_word_delim(c)) {
            if (tok_len) {
                tok[tok_len] = '\0';
                if (map_get_len_hash(stop, tok, tok_len, tok_hash) < 0) {
                    ++words;
                    len_sum += (double)tok_len;
                    len_sq_sum += (double)tok_len * (double)tok_len;
                    vowel_rate_sum += (double)tok_vowels / (double)tok_len;

                    if (add_to_dict) {
                        int inserted;
                        id = map_get_or_add_len_hash(dict, tok, tok_len, tok_hash, &inserted);
                        if (inserted) {
                            int slot = id;
                            id = (*dict_size)++;
                            ensure_marks(seen, pos, mark_cap, *dict_size);
                            map_fill_added_slot(dict, slot, xstrndup_local(tok, tok_len), tok_len, id);
                        }
                    } else {
                        id = map_get_len_hash(dict, tok, tok_len, tok_hash);
                    }
                    if (id >= 0) {
                        ensure_marks(seen, pos, mark_cap, id + 1);
                        if ((*seen)[id] != mark) {
                            (*seen)[id] = mark;
                            (*pos)[id] = terms->size;
                            termvec_push(terms, id, 1);
                        } else {
                            ++terms->data[(*pos)[id]].cnt;
                        }
                    }
                }
                tok_len = 0;
                tok_hash = FNV_OFFSET;
                tok_vowels = 0;
            }
            if (!c) break;
        } else {
            char lc = fast_tolower(c);
            if (tok_len + 1 >= tok_cap) {
                size_t new_cap = tok_cap << 1;
                if (tok == stack_tok) {
                    tok = (char *)xmalloc(new_cap);
                    memcpy(tok, stack_tok, tok_len);
                } else {
                    tok = (char *)xrealloc(tok, new_cap);
                }
                tok_cap = new_cap;
            }
            tok[tok_len++] = lc;
            tok_hash = hash_step(tok_hash, (unsigned char)lc);
            if (fast_isvowel_lower(lc)) ++tok_vowels;
        }
    }

    for (i = 0; i < (size_t)terms->size; ++i) {
        sem_sq += (double)terms->data[i].cnt * (double)terms->data[i].cnt;
    }
    *sem_norm = sem_sq > 0.0 ? 1.0 / sqrt(sem_sq) : 0.0;

    raw[0] = words ? len_sum / (double)words : 0.0;
    raw[1] = words ? len_sq_sum / (double)words - raw[0] * raw[0] : 0.0;
    if (raw[1] < 0.0 && raw[1] > -1e-12) raw[1] = 0.0;
    raw[2] = (double)words;
    raw[3] = words ? vowel_rate_sum / (double)words : 0.0;
    raw[4] = nonspace ? (double)punct / (double)nonspace : 0.0;
    raw[5] = nonspace ? (double)upper / (double)nonspace : 0.0;
    raw[6] = nonspace ? (double)digit / (double)nonspace : 0.0;
    minmax_normalize7(raw, st, st_norm);
    if (tok != stack_tok) free(tok);
}

static void parse_document(
    const HashMap *stop,
    HashMap *dict,
    SentenceVec *sentences,
    int **seen,
    int **pos,
    int *mark_cap,
    int *dict_size
) {
    long len = 0;
    char *doc = read_file_all("document.txt", &len);
    const char *start = doc;
    const char *p = doc;
    int mark = 1;

    map_use_static(dict, g_dict_keys, g_dict_lens, g_dict_values, STATIC_DICT_CAP);
    sentences->data = NULL;
    sentences->size = sentences->cap = 0;

    while (1) {
        if (*p == '\0' || is_sentence_delim(*p)) {
            const char *end = (*p == '\0') ? p : p + 1;
            const char *s_start = start;
            const char *s_end = end;
            while (s_start < s_end && fast_isspace((unsigned char)*s_start)) ++s_start;
            while (s_end > s_start && fast_isspace((unsigned char)s_end[-1])) --s_end;
            if (s_start < s_end) {
                TermVec terms;
                Sentence s;
                s.text = (char *)s_start;
                s.text_len = (size_t)(s_end - s_start);
                s.index = sentences->size;
                s.score = 0.0;
                parse_text_features(
                    s.text, s.text_len, stop, dict, 1, seen, pos, mark_cap, mark++,
                    dict_size, &terms, s.st, &s.st_norm, &s.sem_norm
                );
                s.terms = terms.data;
                s.nnz = terms.size;
                svec_push(sentences, s);
            }
            if (*p == '\0') break;
            start = p + 1;
        }
        ++p;
    }
}

static void score_sentences(
    SentenceVec *sentences,
    const char *query,
    size_t query_len,
    const HashMap *stop,
    HashMap *dict,
    int **seen,
    int **pos,
    int *mark_cap,
    int *dict_size,
    double alpha
) {
    TermVec q_terms;
    double q_st[7], q_st_norm, q_sem_norm;
    const int q_mark = 1000000000;
    int i, j;

    parse_text_features(
        query, query_len, stop, dict, 0, seen, pos, mark_cap, q_mark,
        dict_size, &q_terms, q_st, &q_st_norm, &q_sem_norm
    );

    for (i = 0; i < sentences->size; ++i) {
        Sentence *s = &sentences->data[i];
        double sem = 0.0, stru = 0.0;
        if (q_sem_norm > 0.0 && s->sem_norm > 0.0) {
            for (j = 0; j < s->nnz; ++j) {
                int id = s->terms[j].id;
                if ((*seen)[id] == q_mark) {
                    sem += ((double)s->terms[j].cnt * s->sem_norm) *
                           ((double)q_terms.data[(*pos)[id]].cnt * q_sem_norm);
                }
            }
        }
        if (q_st_norm > 0.0 && s->st_norm > 0.0) {
            double dot = 0.0;
            for (j = 0; j < 7; ++j) dot += q_st[j] * s->st[j];
            stru = dot * q_st_norm * s->st_norm;
        }
        s->score = alpha * sem + (1.0 - alpha) * stru;
    }

    free(q_terms.data);
}

static int cmp_sentence_score(const void *a, const void *b) {
    const Sentence *sa = (const Sentence *)a;
    const Sentence *sb = (const Sentence *)b;
    if (sa->score > sb->score) return -1;
    if (sa->score < sb->score) return 1;
    if (sa->index < sb->index) return -1;
    if (sa->index > sb->index) return 1;
    return 0;
}

static int sentence_better(const Sentence *a, const Sentence *b) {
    if (a->score > b->score) return 1;
    if (a->score < b->score) return 0;
    return a->index < b->index;
}

static void output_top_k(SentenceVec *sentences, int k) {
    int n = sentences->size;
    int i, out_n;
    if (k <= 0 || n <= 0) return;
    if (k > n) k = n;

    if (n > 64 && k >= n / 2) {
        qsort(sentences->data, (size_t)n, sizeof(Sentence), cmp_sentence_score);
        for (i = 0; i < k; ++i) {
            fwrite(sentences->data[i].text, 1, sentences->data[i].text_len, stdout);
            putchar('\n');
        }
        return;
    }

    {
        int stack_top[64];
        int *top = k <= 64 ? stack_top : (int *)xmalloc((size_t)k * sizeof(int));
        int top_n = 0;
        for (i = 0; i < n; ++i) {
            if (top_n < k || sentence_better(&sentences->data[i], &sentences->data[top[top_n - 1]])) {
                int pos = top_n < k ? top_n++ : k - 1;
                while (pos > 0 && sentence_better(&sentences->data[i], &sentences->data[top[pos - 1]])) {
                    top[pos] = top[pos - 1];
                    --pos;
                }
                top[pos] = i;
            }
        }
        out_n = top_n < k ? top_n : k;
        for (i = 0; i < out_n; ++i) {
            Sentence *s = &sentences->data[top[i]];
            fwrite(s->text, 1, s->text_len, stdout);
            putchar('\n');
        }
        if (top != stack_top) free(top);
    }
}

int main(void) {
    HashMap stop, dict;
    SentenceVec sentences;
    char *stop_buf = NULL;
    char *query;
    size_t query_len = 0;
    int *seen = NULL, *pos = NULL;
    int mark_cap = 0, dict_size = 0;
    double alpha = 0.0;
    int k = 0;

    load_stop_words(&stop, &stop_buf);
    parse_document(&stop, &dict, &sentences, &seen, &pos, &mark_cap, &dict_size);

    query = read_line_stdin();
    query_len = strlen(query);
    if (scanf("%lf", &alpha) != 1) die("missing weight");
    if (scanf("%d", &k) != 1) die("missing K");

    score_sentences(&sentences, query, query_len, &stop, &dict, &seen, &pos, &mark_cap, &dict_size, alpha);
    output_top_k(&sentences, k);

    (void)stop_buf;
    (void)query;
    (void)seen;
    (void)pos;
    return 0;
}

