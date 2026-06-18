#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    char **keys;
    int *values;
    size_t cap;
    size_t size;
} HashMap;

typedef struct {
    char *text;
    int *ids;
    int *cnts;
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

typedef struct {
    int *data;
    int size;
    int cap;
} IntVec;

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

static char *xstrdup_local(const char *s) {
    size_t n = strlen(s) + 1;
    char *p = (char *)xmalloc(n);
    memcpy(p, s, n);
    return p;
}

static unsigned long long hash_str(const char *s) {
    unsigned long long h = 1469598103934665603ull;
    while (*s) {
        h ^= (unsigned char)*s++;
        h *= 1099511628211ull;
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

static void map_init(HashMap *m, size_t hint) {
    m->cap = next_pow2(hint * 2 + 16);
    m->size = 0;
    m->keys = (char **)calloc(m->cap, sizeof(char *));
    m->values = (int *)xmalloc(m->cap * sizeof(int));
    if (!m->keys) die("memory allocation failed");
}

static void map_rehash(HashMap *m, size_t new_cap) {
    char **old_keys = m->keys;
    int *old_values = m->values;
    size_t old_cap = m->cap;
    size_t i;

    m->cap = next_pow2(new_cap);
    m->size = 0;
    m->keys = (char **)calloc(m->cap, sizeof(char *));
    m->values = (int *)xmalloc(m->cap * sizeof(int));
    if (!m->keys) die("memory allocation failed");

    for (i = 0; i < old_cap; ++i) {
        if (old_keys[i]) {
            unsigned long long h = hash_str(old_keys[i]);
            size_t pos = (size_t)h & (m->cap - 1);
            while (m->keys[pos]) pos = (pos + 1) & (m->cap - 1);
            m->keys[pos] = old_keys[i];
            m->values[pos] = old_values[i];
            ++m->size;
        }
    }
    free(old_keys);
    free(old_values);
}

static int map_get(const HashMap *m, const char *key) {
    unsigned long long h;
    size_t pos;
    if (!m->cap) return -1;
    h = hash_str(key);
    pos = (size_t)h & (m->cap - 1);
    while (m->keys[pos]) {
        if (strcmp(m->keys[pos], key) == 0) return m->values[pos];
        pos = (pos + 1) & (m->cap - 1);
    }
    return -1;
}

static void map_put(HashMap *m, char *key, int value) {
    unsigned long long h;
    size_t pos;
    if ((m->size + 1) * 10 >= m->cap * 7) map_rehash(m, m->cap << 1);
    h = hash_str(key);
    pos = (size_t)h & (m->cap - 1);
    while (m->keys[pos]) {
        if (strcmp(m->keys[pos], key) == 0) {
            m->values[pos] = value;
            return;
        }
        pos = (pos + 1) & (m->cap - 1);
    }
    m->keys[pos] = key;
    m->values[pos] = value;
    ++m->size;
}

static void ivec_push(IntVec *v, int x) {
    if (v->size == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (int *)xrealloc(v->data, (size_t)v->cap * sizeof(int));
    }
    v->data[v->size++] = x;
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

static void lower_ascii_inplace(char *s) {
    while (*s) {
        *s = fast_tolower((unsigned char)*s);
        ++s;
    }
}

static void load_stop_words(HashMap *stop, char **stop_buf_holder) {
    long len = 0;
    char *buf = read_file_all("stopList.txt", &len);
    char *p = buf;
    map_init(stop, 1024);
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
            lower_ascii_inplace(line);
            if (map_get(stop, line) < 0) map_put(stop, line, 1);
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

static char *copy_trimmed(const char *start, const char *end) {
    size_t n;
    char *s;
    while (start < end && fast_isspace((unsigned char)*start)) ++start;
    while (end > start && fast_isspace((unsigned char)end[-1])) --end;
    n = (size_t)(end - start);
    s = (char *)xmalloc(n + 1);
    if (n) memcpy(s, start, n);
    s[n] = '\0';
    return s;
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
    const HashMap *stop,
    HashMap *dict,
    int add_to_dict,
    int **seen,
    int **pos,
    int *mark_cap,
    int mark,
    int *dict_size,
    IntVec *ids,
    IntVec *cnts,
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
    int tok_vowels = 0;
    size_t i;
    const char *p;

    ids->data = NULL;
    ids->size = ids->cap = 0;
    cnts->data = NULL;
    cnts->size = cnts->cap = 0;

    for (p = text;; ++p) {
        unsigned char c = (unsigned char)*p;
        int id;

        if (c) {
            if (!fast_isspace(c)) ++nonspace;
            if (fast_ispunct(c)) ++punct;
            if (fast_isupper(c)) ++upper;
            if (fast_isdigit(c)) ++digit;
        }

        if (!c || is_word_delim(c)) {
            if (tok_len) {
                tok[tok_len] = '\0';
                if (map_get(stop, tok) < 0) {
                    ++words;
                    len_sum += (double)tok_len;
                    len_sq_sum += (double)tok_len * (double)tok_len;
                    vowel_rate_sum += (double)tok_vowels / (double)tok_len;

                    id = map_get(dict, tok);
                    if (id < 0 && add_to_dict) {
                        id = (*dict_size)++;
                        ensure_marks(seen, pos, mark_cap, *dict_size);
                        map_put(dict, xstrdup_local(tok), id);
                    }
                    if (id >= 0) {
                        ensure_marks(seen, pos, mark_cap, id + 1);
                        if ((*seen)[id] != mark) {
                            (*seen)[id] = mark;
                            (*pos)[id] = ids->size;
                            ivec_push(ids, id);
                            ivec_push(cnts, 1);
                        } else {
                            ++cnts->data[(*pos)[id]];
                        }
                    }
                }
                tok_len = 0;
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
            if (fast_isvowel_lower(lc)) ++tok_vowels;
        }
    }

    for (i = 0; i < (size_t)cnts->size; ++i) sem_sq += (double)cnts->data[i] * (double)cnts->data[i];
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

    map_init(dict, 1024);
    sentences->data = NULL;
    sentences->size = sentences->cap = 0;

    while (1) {
        if (*p == '\0' || is_sentence_delim(*p)) {
            const char *end = (*p == '\0') ? p : p + 1;
            char *text = copy_trimmed(start, end);
            if (*text) {
                IntVec ids, cnts;
                Sentence s;
                s.text = text;
                s.index = sentences->size;
                s.score = 0.0;
                parse_text_features(
                    s.text, stop, dict, 1, seen, pos, mark_cap, mark++,
                    dict_size, &ids, &cnts, s.st, &s.st_norm, &s.sem_norm
                );
                s.ids = ids.data;
                s.cnts = cnts.data;
                s.nnz = ids.size;
                svec_push(sentences, s);
            } else {
                free(text);
            }
            if (*p == '\0') break;
            start = p + 1;
        }
        ++p;
    }
    free(doc);
}

static void score_sentences(
    SentenceVec *sentences,
    const char *query,
    const HashMap *stop,
    HashMap *dict,
    int **seen,
    int **pos,
    int *mark_cap,
    int *dict_size,
    double alpha
) {
    IntVec q_ids, q_cnts;
    double q_st[7], q_st_norm, q_sem_norm;
    const int q_mark = 1000000000;
    int i, j;

    parse_text_features(
        query, stop, dict, 0, seen, pos, mark_cap, q_mark,
        dict_size, &q_ids, &q_cnts, q_st, &q_st_norm, &q_sem_norm
    );

    for (i = 0; i < sentences->size; ++i) {
        Sentence *s = &sentences->data[i];
        double sem = 0.0, stru = 0.0;
        if (q_sem_norm > 0.0 && s->sem_norm > 0.0) {
            for (j = 0; j < s->nnz; ++j) {
                int id = s->ids[j];
                if ((*seen)[id] == q_mark) {
                    sem += ((double)s->cnts[j] * s->sem_norm) *
                           ((double)q_cnts.data[(*pos)[id]] * q_sem_norm);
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

    free(q_ids.data);
    free(q_cnts.data);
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
        for (i = 0; i < k; ++i) puts(sentences->data[i].text);
        return;
    }

    {
        int *top = (int *)xmalloc((size_t)k * sizeof(int));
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
        for (i = 0; i < out_n; ++i) puts(sentences->data[top[i]].text);
        free(top);
    }
}

int main(void) {
    HashMap stop, dict;
    SentenceVec sentences;
    char *stop_buf = NULL;
    char *query;
    int *seen = NULL, *pos = NULL;
    int mark_cap = 0, dict_size = 0;
    double alpha = 0.0;
    int k = 0;

    load_stop_words(&stop, &stop_buf);
    parse_document(&stop, &dict, &sentences, &seen, &pos, &mark_cap, &dict_size);

    query = read_line_stdin();
    if (scanf("%lf", &alpha) != 1) die("missing weight");
    if (scanf("%d", &k) != 1) die("missing K");

    score_sentences(&sentences, query, &stop, &dict, &seen, &pos, &mark_cap, &dict_size, alpha);
    output_top_k(&sentences, k);

    (void)stop_buf;
    (void)query;
    (void)seen;
    (void)pos;
    return 0;
}

