#if defined(__GNUC__) && !defined(__clang__) && !defined(SMALL)
#pragma GCC optimize("O3,unroll-loops")
#endif

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#if defined(__unix__) || defined(__APPLE__)
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

#ifdef _WIN32
#include <windows.h>
#endif

#if defined(__SSE2__) || (defined(_M_X64) || defined(_M_IX86_FP) && _M_IX86_FP >= 2)
#include <emmintrin.h>
#endif

typedef uint32_t u32;
typedef uint64_t u64;

#if defined(_WIN32)
__attribute__((used, optimize("no-tree-loop-distribute-patterns")))
void *memcpy(void *d, const void *s, size_t n) { unsigned char *a = d; const unsigned char *b = s; while (n--) *a++ = *b++; return d; }
__attribute__((used, optimize("no-tree-loop-distribute-patterns")))
void *memset(void *d, int c, size_t n) { unsigned char *a = d; while (n--) *a++ = (unsigned char)c; return d; }
__attribute__((used, optimize("no-tree-loop-distribute-patterns")))
void *memmove(void *d, const void *s, size_t n) { unsigned char *a = d; const unsigned char *b = s; if (a < b) { while (n--) *a++ = *b++; } else { a += n; b += n; while (n--) *--a = *--b; } return d; }
#endif

#ifdef _WIN32
static HANDLE g_heap;
#define malloc(n)    HeapAlloc(g_heap, 0, (n))
#define calloc(a, b) HeapAlloc(g_heap, HEAP_ZERO_MEMORY, (size_t)(a) * (size_t)(b))
#define realloc(p, n) HeapReAlloc(g_heap, 0, (p), (n))
#define free(p)      HeapFree(g_heap, 0, (p))
#define exit(x)      ExitProcess((UINT)(x))
#endif

#define FNV0 1469598103934665603ULL
#define FNVP 1099511628211ULL

#define C_SPACE 1u
#define C_DELIM 2u
#define C_PUNCT 4u
#define C_UPPER 8u
#define C_DIGIT 16u
#define C_VOWEL 32u
static unsigned char cls[256], lo[256];

#define IS_SPACE(c) (cls[(unsigned char)(c)] & C_SPACE)
#define IS_PUNCT(c) (cls[(unsigned char)(c)] & C_PUNCT)
#define IS_UPPER(c) (cls[(unsigned char)(c)] & C_UPPER)
#define IS_DIGIT(c) (cls[(unsigned char)(c)] & C_DIGIT)
#define LOWER(c) (lo[(unsigned char)(c)])
#define IS_VOWEL(c) (cls[(unsigned char)(c)] & C_VOWEL)

typedef struct {
    char *data;
    size_t len, cap;
} Pool;

typedef struct {
    char *s;
    u32 len;
    u64 h;
    int id;
} HEntry;

typedef struct {
    HEntry *e;
    u32 mask, count;
    int dyn;
} HTable;

typedef struct {
    int id, cnt;
} Term;

typedef struct {
    char *out;
    int out_len;
    int term_start, term_count;
    double inv_sem;
    double st[7];
    double inv_st;
} Sentence;

#define FAST_STOP_CAP 4096u
#define FAST_DICT_CAP 8192u
#define FAST_SENT_CAP 1024
#define FAST_TERM_CAP 8192

static Pool word_pool;
static HTable stop_ht, dict_ht;
static HEntry stop_fast[FAST_STOP_CAP], dict_fast[FAST_DICT_CAP];
static Sentence sent_fast[FAST_SENT_CAP];
static Term term_fast[FAST_TERM_CAP];
static int seen_mark_fast[FAST_DICT_CAP], seen_pos_fast[FAST_DICT_CAP], qcnt_fast[FAST_DICT_CAP];
static int best_fast[FAST_SENT_CAP];
static double best_score_fast[FAST_SENT_CAP];
static char tmp_fast[65536], out_fast[65536];
static Sentence *sentences = sent_fast;
static int sent_count, sent_cap = FAST_SENT_CAP, sent_dyn;
static Term *terms = term_fast;
static int term_count, term_cap = FAST_TERM_CAP, term_dyn;
static int *seen_mark = seen_mark_fast, *seen_pos = seen_pos_fast;
static int seen_cap = FAST_DICT_CAP, seen_dyn;

static void init_cls(void) {
    int i;
    for (i = 0; i < 256; ++i) lo[i] = (unsigned char)i;
    cls[' '] = cls['\t'] = cls['\n'] = cls['\r'] = cls['\v'] = cls['\f'] = C_SPACE | C_DELIM;
    for (i = 33; i <= 47; ++i) cls[i] |= C_PUNCT | (i == '\'' ? 0 : C_DELIM);
    for (i = 58; i <= 64; ++i) cls[i] |= C_PUNCT | C_DELIM;
    for (i = 91; i <= 96; ++i) cls[i] |= C_PUNCT | (i == '\'' ? 0 : C_DELIM);
    for (i = 123; i <= 126; ++i) cls[i] |= C_PUNCT | C_DELIM;
    for (i = 'A'; i <= 'Z'; ++i) { cls[i] |= C_UPPER; lo[i] = (unsigned char)(i + 32); }
    for (i = '0'; i <= '9'; ++i) cls[i] |= C_DIGIT;
    cls['a'] |= C_VOWEL; cls['e'] |= C_VOWEL; cls['i'] |= C_VOWEL; cls['o'] |= C_VOWEL; cls['u'] |= C_VOWEL;
    cls['A'] |= C_VOWEL; cls['E'] |= C_VOWEL; cls['I'] |= C_VOWEL; cls['O'] |= C_VOWEL; cls['U'] |= C_VOWEL;
}

static double fsqrt(double x) {
    if (x <= 0.0) return 0.0;
#if defined(__SSE2__) || (defined(_M_X64) || defined(_M_IX86_FP) && _M_IX86_FP >= 2)
    return _mm_cvtsd_f64(_mm_sqrt_sd(_mm_setzero_pd(), _mm_set_sd(x)));
#elif defined(__GNUC__) || defined(__clang__)
    return __builtin_sqrt(x);
#else
    double r = x > 1.0 ? x : 1.0;
    int i;
    for (i = 0; i < 8; ++i) r = 0.5 * (r + x / r);
    return r;
#endif
}

static void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n);
    if (!q) exit(1);
    return q;
}

static char *pool_add(Pool *p, const char *s, u32 len) {
    char *r;
    size_t need = p->len + (size_t)len + 1;
    if (need > p->cap) {
        size_t nc = p->cap ? p->cap << 1 : 8192;
        while (nc < need) nc <<= 1;
        p->data = (char *)xrealloc(p->data, nc);
        p->cap = nc;
    }
    r = p->data + p->len;
    memcpy(r, s, len);
    r[len] = 0;
    p->len = need;
    return r;
}

static inline int keyeq(const char *a, const char *b, u32 n) {
    u32 i;
    for (i = 0; i < n; ++i) if (a[i] != b[i]) return 0;
    return 1;
}

static void ht_init_fixed(HTable *h, HEntry *e, u32 cap) {
    h->e = e;
    h->mask = cap - 1;
    h->count = 0;
    h->dyn = 0;
}

static void ht_rehash(HTable *h) {
    HEntry *old = h->e;
    int old_dyn = h->dyn;
    u32 oldn = h->mask + 1, n = oldn << 1, i;
    h->e = (HEntry *)calloc(n, sizeof(HEntry));
    if (!h->e) exit(1);
    h->mask = n - 1;
    h->count = 0;
    h->dyn = 1;
    for (i = 0; i < oldn; ++i) {
        if (old[i].s) {
            u32 p = (u32)old[i].h & h->mask;
            while (h->e[p].s) p = (p + 1) & h->mask;
            h->e[p] = old[i];
            ++h->count;
        }
    }
    if (old_dyn) free(old);
}

static int ht_find(HTable *h, const char *s, u32 len, u64 hv) {
    u32 p = (u32)hv & h->mask;
    for (;;) {
        HEntry *e = h->e + p;
        if (!e->s) return -1;
        if (e->h == hv && e->len == len && keyeq(e->s, s, len)) return e->id;
        p = (p + 1) & h->mask;
    }
}

static int ht_add(HTable *h, Pool *pool, const char *s, u32 len, u64 hv, int id) {
    u32 p;
    if ((h->count + 1) * 10u > (h->mask + 1) * 7u) ht_rehash(h);
    p = (u32)hv & h->mask;
    for (;;) {
        HEntry *e = h->e + p;
        if (!e->s) {
            e->s = pool_add(pool, s, len);
            e->len = len;
            e->h = hv;
            e->id = id;
            ++h->count;
            return id;
        }
        if (e->h == hv && e->len == len && keyeq(e->s, s, len)) return e->id;
        p = (p + 1) & h->mask;
    }
}

static int ht_add_ref(HTable *h, char *s, u32 len, u64 hv, int id) {
    u32 p;
    if ((h->count + 1) * 10u > (h->mask + 1) * 7u) ht_rehash(h);
    p = (u32)hv & h->mask;
    for (;;) {
        HEntry *e = h->e + p;
        if (!e->s) {
            e->s = s;
            e->len = len;
            e->h = hv;
            e->id = id;
            ++h->count;
            return id;
        }
        if (e->h == hv && e->len == len && keyeq(e->s, s, len)) return e->id;
        p = (p + 1) & h->mask;
    }
}

static int dict_get_add(const char *s, u32 len, u64 hv) {
    int id = ht_find(&dict_ht, s, len, hv);
    if (id >= 0) return id;
    return ht_add(&dict_ht, &word_pool, s, len, hv, (int)dict_ht.count);
}

static void ensure_sent(void) {
    if (sent_count >= sent_cap) {
        Sentence *old = sentences;
        int old_dyn = sent_dyn;
        sent_cap = sent_cap ? sent_cap << 1 : 256;
        sentences = (Sentence *)malloc((size_t)sent_cap * sizeof(Sentence));
        if (!sentences) exit(1);
        memcpy(sentences, old, (size_t)sent_count * sizeof(Sentence));
        if (old_dyn) free(old);
        sent_dyn = 1;
    }
}

static void ensure_terms(void) {
    if (term_count >= term_cap) {
        Term *old = terms;
        int old_dyn = term_dyn;
        term_cap = term_cap ? term_cap << 1 : 4096;
        terms = (Term *)malloc((size_t)term_cap * sizeof(Term));
        if (!terms) exit(1);
        memcpy(terms, old, (size_t)term_count * sizeof(Term));
        if (old_dyn) free(old);
        term_dyn = 1;
    }
}

static void ensure_seen(void) {
    int need = (int)dict_ht.count;
    if (need > seen_cap) {
        int old_cap = seen_cap;
        int *old_mark = seen_mark, *old_pos = seen_pos;
        int old_dyn = seen_dyn;
        seen_cap = seen_cap ? seen_cap << 1 : 1024;
        while (seen_cap < need) seen_cap <<= 1;
        seen_mark = (int *)malloc((size_t)seen_cap * sizeof(int));
        seen_pos = (int *)malloc((size_t)seen_cap * sizeof(int));
        if (!seen_mark || !seen_pos) exit(1);
        memcpy(seen_mark, old_mark, (size_t)old_cap * sizeof(int));
        memcpy(seen_pos, old_pos, (size_t)old_cap * sizeof(int));
        memset(seen_mark + old_cap, 0, (size_t)(seen_cap - old_cap) * sizeof(int));
        if (old_dyn) {
            free(old_mark);
            free(old_pos);
        }
        seen_dyn = 1;
    }
}

static char *read_file(const char *name, size_t *len) {
#if defined(__unix__) || defined(__APPLE__)
    int fd = open(name, O_RDONLY);
    struct stat st;
    char *buf;
    size_t off = 0, n;
    if (fd < 0 || fstat(fd, &st) != 0) exit(1);
    n = (size_t)st.st_size;
    buf = (char *)malloc(n + 1);
    if (!buf) exit(1);
    while (off < n) {
        ssize_t r = read(fd, buf + off, n - off);
        if (r <= 0) break;
        off += (size_t)r;
    }
    close(fd);
    buf[off] = 0;
    *len = off;
    return buf;
#else
    HANDLE f = CreateFileA(name, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE,
                           NULL, OPEN_EXISTING, FILE_FLAG_SEQUENTIAL_SCAN, NULL);
    LARGE_INTEGER sz;
    char *buf;
    size_t n, off = 0;
    DWORD got;
    if (f == INVALID_HANDLE_VALUE || !GetFileSizeEx(f, &sz)) exit(1);
    n = (size_t)sz.QuadPart;
    buf = (char *)malloc(n + 1);
    if (!buf) exit(1);
    while (off < n) {
        if (!ReadFile(f, buf + off, (DWORD)(n - off), &got, NULL) || got == 0) break;
        off += got;
    }
    CloseHandle(f);
    buf[off] = 0;
    *len = off;
    return buf;
#endif
}

static void load_stop(char *buf, size_t n) {
    size_t i = 0;
    ht_init_fixed(&stop_ht, stop_fast, FAST_STOP_CAP);
    while (i < n) {
        size_t a, b, j, next;
        u32 len = 0;
        u64 hv = FNV0;
        while (i < n && (buf[i] == '\n' || buf[i] == '\r')) ++i;
        a = i;
        while (i < n && buf[i] != '\n' && buf[i] != '\r') ++i;
        b = i;
        next = i;
        while (next < n && (buf[next] == '\n' || buf[next] == '\r')) ++next;
        while (a < b && IS_SPACE(buf[a])) ++a;
        while (b > a && IS_SPACE(buf[b - 1])) --b;
        for (j = a; j < b; ++j) {
            unsigned char c = LOWER((unsigned char)buf[j]);
            buf[a + len++] = (char)c;
            hv ^= c;
            hv *= FNVP;
        }
        buf[a + len] = 0;
        if (len) ht_add_ref(&stop_ht, buf + a, len, hv, 1);
        i = next;
    }
}

static void norm_struct(double *v, double *inv_out) {
    int i;
    double mn = v[0], mx = v[0], ss = 0.0;
    for (i = 1; i < 7; ++i) {
        if (v[i] < mn) mn = v[i];
        if (v[i] > mx) mx = v[i];
    }
    if (mx > mn) {
        double d = mx - mn;
        for (i = 0; i < 7; ++i) {
            v[i] = (v[i] - mn) / d;
            ss += v[i] * v[i];
        }
    } else {
        for (i = 0; i < 7; ++i) v[i] = 0.0;
    }
    *inv_out = ss > 0.0 ? 1.0 / fsqrt(ss) : 0.0;
}

static void parse_range(char *buf, int l, int r, char *tmp, int is_doc, int *qcnt, double *q_ss,
                        double *st, double *inv_st, double *sem_ss) {
    int i = l, words = 0, nonsp = 0, punct = 0, upper = 0, digit = 0;
    double sum_len = 0.0, sum_len2 = 0.0, sum_vowel = 0.0;
    *sem_ss = 0.0;
    while (i < r) {
        unsigned cl = cls[(unsigned char)buf[i]];
        if (cl & C_DELIM) {
            nonsp += !(cl & C_SPACE);
            punct += !(cl & C_SPACE);
            ++i;
        } else {
            u32 len = 0, vowels = 0;
            u64 hv = FNV0;
            do {
                unsigned char c = (unsigned char)buf[i];
                unsigned char lc;
                cl = cls[c];
                ++nonsp;
                punct += (cl & C_PUNCT) != 0;
                upper += (cl & C_UPPER) != 0;
                digit += (cl & C_DIGIT) != 0;
                vowels += (cl & C_VOWEL) != 0;
                lc = lo[c];
                tmp[len++] = (char)lc;
                hv ^= lc;
                hv *= FNVP;
                ++i;
            } while (i < r && !(cls[(unsigned char)buf[i]] & C_DELIM));
            if (len && ht_find(&stop_ht, tmp, len, hv) < 0) {
                int id;
                ++words;
                sum_len += (double)len;
                sum_len2 += (double)len * (double)len;
                sum_vowel += (double)vowels / (double)len;
                if (is_doc) {
                    int mark = sent_count + 1;
                    id = dict_get_add(tmp, len, hv);
                    ensure_seen();
                    if (seen_mark[id] != mark) {
                        ensure_terms();
                        seen_mark[id] = mark;
                        seen_pos[id] = term_count;
                        terms[term_count].id = id;
                        terms[term_count].cnt = 1;
                        ++term_count;
                        *sem_ss += 1.0;
                    } else {
                        int p = seen_pos[id];
                        int old = terms[p].cnt++;
                        *sem_ss += (double)(old + old + 1);
                    }
                } else {
                    id = ht_find(&dict_ht, tmp, len, hv);
                    if (id >= 0) {
                        int old = qcnt[id]++;
                        *q_ss += (double)(old + old + 1);
                    }
                }
            }
        }
    }
    if (words) {
        double avg = sum_len / (double)words;
        st[0] = avg;
        st[1] = sum_len2 / (double)words - avg * avg;
        if (st[1] < 0.0 && st[1] > -1e-12) st[1] = 0.0;
        st[2] = (double)words;
        st[3] = sum_vowel / (double)words;
    } else {
        st[0] = st[1] = st[2] = st[3] = 0.0;
    }
    if (nonsp) {
        st[4] = (double)punct / (double)nonsp;
        st[5] = (double)upper / (double)nonsp;
        st[6] = (double)digit / (double)nonsp;
    } else {
        st[4] = st[5] = st[6] = 0.0;
    }
    norm_struct(st, inv_st);
}

static void parse_document(char *doc, size_t n, char *tmp) {
    int start = 0, i;
    ht_init_fixed(&dict_ht, dict_fast, FAST_DICT_CAP);
    for (i = 0; i <= (int)n; ++i) {
        int cut = (i == (int)n || doc[i] == '.' || doc[i] == '?' || doc[i] == '!' || doc[i] == '\n');
        if (cut) {
            int raw_l = start, raw_r = i + (i < (int)n ? 1 : 0);
            int out_l = raw_l, out_r = raw_r;
            double sem_ss, st[7], inv_st;
            while (out_l < out_r && IS_SPACE((unsigned char)doc[out_l])) ++out_l;
            while (out_r > out_l && IS_SPACE((unsigned char)doc[out_r - 1])) --out_r;
            if (out_r > out_l) {
                int ts = term_count;
                parse_range(doc, raw_l, raw_r, tmp, 1, NULL, NULL, st, &inv_st, &sem_ss);
                ensure_sent();
                sentences[sent_count].out = doc + out_l;
                sentences[sent_count].out_len = out_r - out_l;
                sentences[sent_count].term_start = ts;
                sentences[sent_count].term_count = term_count - ts;
                sentences[sent_count].inv_sem = sem_ss > 0.0 ? 1.0 / fsqrt(sem_ss) : 0.0;
                memcpy(sentences[sent_count].st, st, sizeof(st));
                sentences[sent_count].inv_st = inv_st;
                ++sent_count;
            }
            start = i + 1;
        }
    }
}

static double parse_double_fast(const char *s, int *p, int n) {
    double x = 0.0, f = 0.1;
    int sign = 1, i = *p;
    while (i < n && IS_SPACE((unsigned char)s[i])) ++i;
    if (i < n && (s[i] == '-' || s[i] == '+')) {
        if (s[i] == '-') sign = -1;
        ++i;
    }
    while (i < n && s[i] >= '0' && s[i] <= '9') x = x * 10.0 + (double)(s[i++] - '0');
    if (i < n && s[i] == '.') {
        ++i;
        while (i < n && s[i] >= '0' && s[i] <= '9') {
            x += (double)(s[i++] - '0') * f;
            f *= 0.1;
        }
    }
    if (i < n && (s[i] == 'e' || s[i] == 'E')) {
        int es = 1, e = 0;
        ++i;
        if (i < n && (s[i] == '-' || s[i] == '+')) {
            if (s[i] == '-') es = -1;
            ++i;
        }
        while (i < n && s[i] >= '0' && s[i] <= '9') e = e * 10 + (s[i++] - '0');
        if (es > 0) while (e--) x *= 10.0;
        else while (e--) x *= 0.1;
    }
    *p = i;
    return sign < 0 ? -x : x;
}

static int parse_int_fast(const char *s, int *p, int n) {
    int x = 0, i = *p;
    while (i < n && IS_SPACE((unsigned char)s[i])) ++i;
    while (i < n && s[i] >= '0' && s[i] <= '9') x = x * 10 + (s[i++] - '0');
    *p = i;
    return x;
}

static double dot7(const double *a, const double *b) {
#if defined(__SSE2__) || (defined(_M_X64) || defined(_M_IX86_FP) && _M_IX86_FP >= 2)
    __m128d s0 = _mm_mul_pd(_mm_loadu_pd(a), _mm_loadu_pd(b));
    __m128d s1 = _mm_mul_pd(_mm_loadu_pd(a + 2), _mm_loadu_pd(b + 2));
    __m128d s2 = _mm_mul_pd(_mm_loadu_pd(a + 4), _mm_loadu_pd(b + 4));
    s0 = _mm_add_pd(s0, s1);
    s0 = _mm_add_pd(s0, s2);
    s0 = _mm_add_pd(s0, _mm_shuffle_pd(s0, s0, 1));
    return _mm_cvtsd_f64(s0) + a[6] * b[6];
#else
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3] +
           a[4]*b[4] + a[5]*b[5] + a[6]*b[6];
#endif
}

static int better(double sa, int ia, double sb, int ib) {
    return sa > sb || (sa == sb && ia < ib);
}

static void idx_sort(int *idx, double *bscore, int n) {
    int i;
    for (i = 1; i < n; ++i) {
        int x = idx[i], j = i - 1;
        double sx = bscore[i];
        while (j >= 0 && better(sx, x, bscore[j], idx[j])) {
            idx[j + 1] = idx[j];
            bscore[j + 1] = bscore[j];
            --j;
        }
        idx[j + 1] = x;
        bscore[j + 1] = sx;
    }
}

static int run(void) {
    size_t stop_n, doc_n, max_tmp;
    char *stop_buf, *doc, *tmp;
    static char query[131072];
    int p = 0, ql = 0, qr, i, k;
    double alpha, q_st[7], q_inv_st, q_sem_ss = 0.0, q_inv_sem;
    int *qcnt, *best;
    double *best_score;
    char *outbuf;
    size_t out_cap = 0, out_len = 0;

#ifdef _WIN32
    g_heap = GetProcessHeap();
#endif

    init_cls();
    stop_buf = read_file("stopList.txt", &stop_n);
    load_stop(stop_buf, stop_n);

    doc = read_file("document.txt", &doc_n);
    word_pool.data = (char *)malloc(doc_n + 1);
    if (!word_pool.data) exit(1);
    word_pool.cap = doc_n + 1;
    max_tmp = doc_n + 1;
#if defined(__unix__) || defined(__APPLE__)
    {
        ssize_t rn = read(0, query, sizeof(query) - 1);
        int in_n;
        if (rn < 0) rn = 0;
        query[rn] = 0;
        in_n = (int)rn;
        while (p < in_n && query[p] != '\n' && query[p] != '\r') ++p;
        qr = p;
        while (qr > ql && IS_SPACE((unsigned char)query[qr - 1])) --qr;
        while (p < in_n && (query[p] == '\n' || query[p] == '\r')) ++p;
        alpha = parse_double_fast(query, &p, in_n);
        while (p < in_n && query[p] != '\n' && query[p] != '\r') ++p;
        while (p < in_n && (query[p] == '\n' || query[p] == '\r')) ++p;
        k = parse_int_fast(query, &p, in_n);
    }
#else
    {
        HANDLE hin = GetStdHandle(STD_INPUT_HANDLE);
        DWORD got;
        int in_n, tot = 0;
        while ((size_t)tot < sizeof(query) - 1) {
            if (!ReadFile(hin, query + tot, (DWORD)(sizeof(query) - 1 - tot), &got, NULL) || got == 0) break;
            tot += (int)got;
        }
        query[tot] = 0;
        in_n = tot;
        while (p < in_n && query[p] != '\n' && query[p] != '\r') ++p;
        qr = p;
        while (qr > ql && IS_SPACE((unsigned char)query[qr - 1])) --qr;
        while (p < in_n && (query[p] == '\n' || query[p] == '\r')) ++p;
        alpha = parse_double_fast(query, &p, in_n);
        while (p < in_n && query[p] != '\n' && query[p] != '\r') ++p;
        while (p < in_n && (query[p] == '\n' || query[p] == '\r')) ++p;
        k = parse_int_fast(query, &p, in_n);
    }
#endif
    if ((size_t)qr + 1 > max_tmp) max_tmp = (size_t)qr + 1;
    if (max_tmp + 1 <= sizeof(tmp_fast)) {
        tmp = tmp_fast;
    } else {
        tmp = (char *)malloc(max_tmp + 1);
        if (!tmp) exit(1);
    }

    parse_document(doc, doc_n, tmp);
    if (k > sent_count) k = sent_count;
    if (k < 0) k = 0;

    if (dict_ht.count <= FAST_DICT_CAP) {
        qcnt = qcnt_fast;
    } else {
        qcnt = (int *)calloc(dict_ht.count ? dict_ht.count : 1, sizeof(int));
        if (!qcnt) exit(1);
    }
    if (k <= FAST_SENT_CAP) {
        best = best_fast;
        best_score = best_score_fast;
    } else {
        best_score = (double *)malloc((size_t)k * sizeof(double));
        best = (int *)malloc((size_t)k * sizeof(int));
        if (!best_score || !best) exit(1);
    }

    {
        double dummy_sem;
        parse_range(query, ql, qr, tmp, 0, qcnt, &q_sem_ss, q_st, &q_inv_st, &dummy_sem);
    }
    q_inv_sem = q_sem_ss > 0.0 ? 1.0 / fsqrt(q_sem_ss) : 0.0;

    for (i = 0; i < sent_count; ++i) {
        Sentence *s = sentences + i;
        double sem = 0.0, str = 0.0, sc;
        int j, end = s->term_start + s->term_count;
        if (q_inv_sem && s->inv_sem) {
            for (j = s->term_start; j < end; ++j) {
                int qc = qcnt[terms[j].id];
                if (qc) sem += (double)terms[j].cnt * (double)qc;
            }
            sem *= q_inv_sem * s->inv_sem;
        }
        if (q_inv_st && s->inv_st) str = dot7(q_st, s->st) * q_inv_st * s->inv_st;
        sc = alpha * sem + (1.0 - alpha) * str;
        if (i < k) {
            best[i] = i;
            best_score[i] = sc;
            if (i == k - 1) idx_sort(best, best_score, k);
        } else if (k && better(sc, i, best_score[k - 1], best[k - 1])) {
            int j = k - 1;
            while (j > 0 && better(sc, i, best_score[j - 1], best[j - 1])) {
                best[j] = best[j - 1];
                best_score[j] = best_score[j - 1];
                --j;
            }
            best[j] = i;
            best_score[j] = sc;
        }
    }

    for (i = 0; i < k; ++i) out_cap += (size_t)sentences[best[i]].out_len + 1;
    if (out_cap <= sizeof(out_fast)) {
        outbuf = out_fast;
    } else {
        outbuf = (char *)malloc(out_cap ? out_cap : 1);
        if (!outbuf) exit(1);
    }
    for (i = 0; i < k; ++i) {
        Sentence *s = sentences + best[i];
        memcpy(outbuf + out_len, s->out, (size_t)s->out_len);
        out_len += (size_t)s->out_len;
        outbuf[out_len++] = '\n';
    }
    if (out_len) {
#if defined(__unix__) || defined(__APPLE__)
        (void)write(1, outbuf, out_len);
#else
        {
            DWORD wn;
            WriteFile(GetStdHandle(STD_OUTPUT_HANDLE), outbuf, (DWORD)out_len, &wn, NULL);
        }
#endif
    }
    return 0;
}

#ifndef NOCRT
int main(void) { return run(); }
#endif
#ifdef _WIN32
void __stdcall xentry(void) { ExitProcess((UINT)run()); }
#endif

