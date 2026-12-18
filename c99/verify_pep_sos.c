/*
 * Independent Strict C99 Zero-Float Exact Arbitrary-Precision Verifier
 * for All-N Lyapunov & Finite-N PEP Sum-of-Squares Certificates.
 *
 * Build:
 *   gcc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_pep_sos.c -o c99/verify_pep_sos
 * Run:
 *   ./c99/verify_pep_sos data
 *
 * Guarantees:
 *   - ZERO floating-point types or operations (no float, double, <math.h>).
 *   - ZERO third-party libraries (no GMP, no JSON libs).
 *   - Exact arbitrary-precision signed BigInt (base 2^32) + exact BigRat (num/den)
 *     for Gram matrix assembly, function-value residual vanishing, and exact
 *     fraction-free Bareiss symmetric diagonal-pivoted PSD certification on ALL
 *     46 certificates (5 All-N Lyapunov + 41 Finite-N PEP).
 */

#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <dirent.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * 1. Exact Arbitrary-Precision Signed BigInt (base 2^32, little-endian)
 * ========================================================================= */
#define MAX_LIMBS 512

typedef struct {
    int sign; /* -1, 0, +1 */
    int len;
    uint32_t d[MAX_LIMBS];
} BigInt;

static void bi_zero(BigInt *a) {
    a->sign = 0;
    a->len = 0;
}

static void bi_trim(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0) {
        a->len--;
    }
    if (a->len == 0) {
        a->sign = 0;
    }
}

static void bi_from_i64(BigInt *a, int64_t v) {
    if (v == 0) {
        bi_zero(a);
        return;
    }
    uint64_t u;
    if (v < 0) {
        a->sign = -1;
        u = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        a->sign = 1;
        u = (uint64_t)v;
    }
    a->d[0] = (uint32_t)(u & 0xFFFFFFFFULL);
    if (u >> 32) {
        a->d[1] = (uint32_t)(u >> 32);
        a->len = 2;
    } else {
        a->len = 1;
    }
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len > b->len) ? 1 : -1;
    for (int i = a->len - 1; i >= 0; i--) {
        if (a->d[i] != b->d[i]) return (a->d[i] > b->d[i]) ? 1 : -1;
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) return (a->sign > b->sign) ? 1 : -1;
    if (a->sign == 0) return 0;
    int c = bi_cmp_abs(a, b);
    return (a->sign > 0) ? c : -c;
}

static void bi_add_abs(BigInt *r, const BigInt *a, const BigInt *b) {
    int m = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0;
    for (int i = 0; i < m; i++) {
        uint64_t va = (i < a->len) ? a->d[i] : 0;
        uint64_t vb = (i < b->len) ? b->d[i] : 0;
        uint64_t s = va + vb + carry;
        r->d[i] = (uint32_t)(s & 0xFFFFFFFFULL);
        carry = s >> 32;
    }
    if (carry) {
        if (m >= MAX_LIMBS) { fprintf(stderr, "BigInt overflow (add)\n"); exit(2); }
        r->d[m++] = (uint32_t)carry;
    }
    r->len = m;
    r->sign = (m > 0) ? 1 : 0;
}

static void bi_sub_abs(BigInt *r, const BigInt *a, const BigInt *b) {
    /* Assumes |a| >= |b| */
    int64_t borrow = 0;
    for (int i = 0; i < a->len; i++) {
        int64_t va = (int64_t)a->d[i];
        int64_t vb = (i < b->len) ? (int64_t)b->d[i] : 0;
        int64_t diff = va - vb - borrow;
        if (diff < 0) {
            diff += (1LL << 32);
            borrow = 1;
        } else {
            borrow = 0;
        }
        r->d[i] = (uint32_t)diff;
    }
    r->len = a->len;
    r->sign = 1;
    bi_trim(r);
}

static void bi_add(BigInt *r, const BigInt *a, const BigInt *b) {
    BigInt tmp;
    if (a->sign == 0) { *r = *b; return; }
    if (b->sign == 0) { *r = *a; return; }
    if (a->sign == b->sign) {
        bi_add_abs(&tmp, a, b);
        tmp.sign = a->sign;
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) {
            bi_zero(&tmp);
        } else if (c > 0) {
            bi_sub_abs(&tmp, a, b);
            tmp.sign = a->sign;
        } else {
            bi_sub_abs(&tmp, b, a);
            tmp.sign = b->sign;
        }
    }
    *r = tmp;
}

static void bi_sub(BigInt *r, const BigInt *a, const BigInt *b) {
    BigInt nb = *b;
    nb.sign = -nb.sign;
    bi_add(r, a, &nb);
}

static void bi_mul(BigInt *r, const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) {
        bi_zero(r);
        return;
    }
    if (a->len + b->len > MAX_LIMBS) {
        fprintf(stderr, "BigInt overflow (mul %d + %d > %d)\n", a->len, b->len, MAX_LIMBS);
        exit(2);
    }
    BigInt tmp;
    memset(&tmp, 0, sizeof(tmp));
    for (int i = 0; i < a->len; i++) {
        uint64_t carry = 0;
        uint64_t ai = a->d[i];
        for (int j = 0; j < b->len; j++) {
            uint64_t cur = (uint64_t)tmp.d[i + j] + ai * (uint64_t)b->d[j] + carry;
            tmp.d[i + j] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
        }
        int k = i + b->len;
        while (carry) {
            uint64_t cur = (uint64_t)tmp.d[k] + carry;
            tmp.d[k] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
            k++;
        }
    }
    tmp.len = a->len + b->len;
    tmp.sign = (a->sign == b->sign) ? 1 : -1;
    bi_trim(&tmp);
    *r = tmp;
}

static int bi_bitlen(const BigInt *a) {
    if (a->len == 0) return 0;
    uint32_t top = a->d[a->len - 1];
    int bits = (a->len - 1) * 32;
    while (top) { bits++; top >>= 1; }
    return bits;
}

static int bi_getbit(const BigInt *a, int pos) {
    int limb = pos / 32;
    if (limb >= a->len) return 0;
    return (int)((a->d[limb] >> (pos % 32)) & 1U);
}

static void bi_setbit(BigInt *a, int pos) {
    int limb = pos / 32;
    if (limb >= MAX_LIMBS) { fprintf(stderr, "BigInt overflow (setbit)\n"); exit(2); }
    while (a->len <= limb) a->d[a->len++] = 0;
    a->d[limb] |= (1U << (pos % 32));
    a->sign = 1;
}

static void bi_shl1(BigInt *a) {
    if (a->sign == 0) return;
    uint32_t carry = 0;
    for (int i = 0; i < a->len; i++) {
        uint32_t nc = a->d[i] >> 31;
        a->d[i] = (a->d[i] << 1) | carry;
        carry = nc;
    }
    if (carry) {
        if (a->len >= MAX_LIMBS) { fprintf(stderr, "BigInt overflow (shl1)\n"); exit(2); }
        a->d[a->len++] = carry;
    }
}

static void bi_shr1(BigInt *a) {
    if (a->sign == 0) return;
    uint32_t carry = 0;
    for (int i = a->len - 1; i >= 0; i--) {
        uint32_t nc = a->d[i] & 1U;
        a->d[i] = (a->d[i] >> 1) | (carry << 31);
        carry = nc;
    }
    bi_trim(a);
}

static void bi_divmod_abs(BigInt *q, BigInt *rem, const BigInt *a, const BigInt *b) {
    if (b->sign == 0) { fprintf(stderr, "Division by zero\n"); exit(2); }
    BigInt abs_a = *a;
    BigInt abs_b = *b;
    abs_a.sign = (abs_a.len > 0) ? 1 : 0;
    abs_b.sign = 1;
    BigInt tq, trem;
    bi_zero(&tq);
    bi_zero(&trem);
    int nbits = bi_bitlen(&abs_a);
    for (int i = nbits - 1; i >= 0; i--) {
        bi_shl1(&trem);
        if (bi_getbit(&abs_a, i)) {
            if (trem.len == 0) { trem.d[0] = 1; trem.len = 1; trem.sign = 1; }
            else trem.d[0] |= 1U;
        }
        if (bi_cmp_abs(&trem, &abs_b) >= 0) {
            bi_sub_abs(&trem, &trem, &abs_b);
            bi_setbit(&tq, i);
        }
    }
    bi_trim(&tq);
    bi_trim(&trem);
    *q = tq;
    *rem = trem;
}

static void bi_divexact(BigInt *q, const BigInt *a, const BigInt *b) {
    if (a->sign == 0) { bi_zero(q); return; }
    int sa = a->sign;
    int sb = b->sign;
    BigInt rem;
    bi_divmod_abs(q, &rem, a, b);
    if (rem.sign != 0) {
        fprintf(stderr, "Exact division failed: nonzero remainder!\n");
        exit(1);
    }
    q->sign = (sa == sb) ? 1 : -1;
}

static void bi_gcd(BigInt *g, const BigInt *a, const BigInt *b) {
    if (a->sign == 0) { *g = *b; g->sign = (g->len > 0) ? 1 : 0; return; }
    if (b->sign == 0) { *g = *a; g->sign = (g->len > 0) ? 1 : 0; return; }
    BigInt u = *a, v = *b;
    u.sign = 1;
    v.sign = 1;
    int shift = 0;
    while (((u.d[0] | v.d[0]) & 1U) == 0) {
        bi_shr1(&u);
        bi_shr1(&v);
        shift++;
    }
    while ((u.d[0] & 1U) == 0) bi_shr1(&u);
    while (v.sign != 0) {
        while ((v.d[0] & 1U) == 0) bi_shr1(&v);
        if (bi_cmp_abs(&u, &v) > 0) {
            BigInt t = u; u = v; v = t;
        }
        bi_sub_abs(&v, &v, &u);
    }
    for (int i = 0; i < shift; i++) bi_shl1(&u);
    *g = u;
}

static void bi_parse_dec(BigInt *a, const char *s, size_t n) {
    bi_zero(a);
    size_t i = 0;
    int neg = 0;
    if (i < n && s[i] == '-') { neg = 1; i++; }
    else if (i < n && s[i] == '+') { i++; }
    BigInt ten, dig;
    bi_from_i64(&ten, 10);
    for (; i < n; i++) {
        if (!isdigit((unsigned char)s[i])) {
            fprintf(stderr, "Invalid decimal char '%c'\n", s[i]);
            exit(1);
        }
        bi_mul(a, a, &ten);
        bi_from_i64(&dig, (int64_t)(s[i] - '0'));
        bi_add(a, a, &dig);
    }
    if (neg && a->sign != 0) a->sign = -1;
}

/* =========================================================================
 * 2. Exact BigRat (num / den with den > 0, gcd(|num|, den) = 1)
 * ========================================================================= */
typedef struct {
    BigInt num;
    BigInt den;
} BigRat;

static void br_zero(BigRat *r) {
    bi_zero(&r->num);
    bi_from_i64(&r->den, 1);
}

static void br_from_i64(BigRat *r, int64_t n, int64_t d) {
    if (d < 0) { n = -n; d = -d; }
    bi_from_i64(&r->num, n);
    bi_from_i64(&r->den, d);
    if (r->num.sign == 0) {
        bi_from_i64(&r->den, 1);
    } else {
        BigInt g;
        bi_gcd(&g, &r->num, &r->den);
        if (g.len > 1 || g.d[0] > 1) {
            bi_divexact(&r->num, &r->num, &g);
            bi_divexact(&r->den, &r->den, &g);
        }
    }
}

static void br_norm(BigRat *r) {
    if (r->den.sign < 0) {
        r->num.sign = -r->num.sign;
        r->den.sign = 1;
    }
    if (r->num.sign == 0) {
        bi_from_i64(&r->den, 1);
        return;
    }
    BigInt g;
    bi_gcd(&g, &r->num, &r->den);
    if (g.len > 1 || g.d[0] > 1) {
        bi_divexact(&r->num, &r->num, &g);
        bi_divexact(&r->den, &r->den, &g);
    }
}

static void br_parse(BigRat *r, const char *s) {
    const char *slash = strchr(s, '/');
    if (!slash) {
        bi_parse_dec(&r->num, s, strlen(s));
        bi_from_i64(&r->den, 1);
    } else {
        bi_parse_dec(&r->num, s, (size_t)(slash - s));
        bi_parse_dec(&r->den, slash + 1, strlen(slash + 1));
    }
    if (r->den.sign <= 0) { fprintf(stderr, "Nonpositive denominator in %s\n", s); exit(1); }
    br_norm(r);
}

static void br_add(BigRat *r, const BigRat *a, const BigRat *b) {
    if (a->num.sign == 0) { *r = *b; return; }
    if (b->num.sign == 0) { *r = *a; return; }
    BigInt t1, t2, num, den;
    bi_mul(&t1, &a->num, &b->den);
    bi_mul(&t2, &b->num, &a->den);
    bi_add(&num, &t1, &t2);
    bi_mul(&den, &a->den, &b->den);
    r->num = num;
    r->den = den;
    br_norm(r);
}

static void br_sub(BigRat *r, const BigRat *a, const BigRat *b) {
    BigRat nb = *b;
    nb.num.sign = -nb.num.sign;
    br_add(r, a, &nb);
}

static void br_mul(BigRat *r, const BigRat *a, const BigRat *b) {
    if (a->num.sign == 0 || b->num.sign == 0) { br_zero(r); return; }
    BigInt num, den;
    bi_mul(&num, &a->num, &b->num);
    bi_mul(&den, &a->den, &b->den);
    r->num = num;
    r->den = den;
    br_norm(r);
}

static void br_div(BigRat *r, const BigRat *a, const BigRat *b) {
    if (b->num.sign == 0) { fprintf(stderr, "BigRat division by zero\n"); exit(1); }
    BigRat inv;
    inv.num = b->den;
    inv.den = b->num;
    if (inv.den.sign < 0) {
        inv.den.sign = 1;
        inv.num.sign = -inv.num.sign;
    }
    br_mul(r, a, &inv);
}

static int br_eq(const BigRat *a, const BigRat *b) {
    return bi_cmp(&a->num, &b->num) == 0 && bi_cmp(&a->den, &b->den) == 0;
}

static int br_cmp(const BigRat *a, const BigRat *b) {
    BigRat d;
    br_sub(&d, a, b);
    return d.num.sign;
}

/* =========================================================================
 * 3. Exact Fraction-Free Bareiss Symmetric Diagonal-Pivoted PSD Verifier
 *    Clears global denominator Q = lcm(den(S[i][j])) -> exact integer M,
 *    then verifies M >= 0 (and exact rank) with ZERO floats!
 * ========================================================================= */
#define MAX_DIM 12

static int verify_psd_bareiss(int d, BigRat S[MAX_DIM][MAX_DIM], int require_spd, int *out_rank) {
    for (int i = 0; i < d; i++) {
        for (int j = i + 1; j < d; j++) {
            if (!br_eq(&S[i][j], &S[j][i])) return 0;
        }
    }
    BigInt lcm_d, g, q;
    bi_from_i64(&lcm_d, 1);
    for (int i = 0; i < d; i++) {
        for (int j = 0; j < d; j++) {
            if (S[i][j].num.sign != 0) {
                bi_gcd(&g, &lcm_d, &S[i][j].den);
                bi_divexact(&q, &S[i][j].den, &g);
                bi_mul(&lcm_d, &lcm_d, &q);
            }
        }
    }
    static BigInt M[MAX_DIM][MAX_DIM];
    for (int i = 0; i < d; i++) {
        for (int j = 0; j < d; j++) {
            if (S[i][j].num.sign == 0) {
                bi_zero(&M[i][j]);
            } else {
                bi_divexact(&q, &lcm_d, &S[i][j].den);
                bi_mul(&M[i][j], &S[i][j].num, &q);
            }
        }
    }

    BigInt prev;
    bi_from_i64(&prev, 1);
    int rank = 0;
    for (int k = 0; k < d; k++) {
        for (int i = k; i < d; i++) {
            if (M[i][i].sign < 0) return 0;
        }
        int piv = k;
        for (int i = k + 1; i < d; i++) {
            if (bi_cmp(&M[i][i], &M[piv][piv]) > 0) piv = i;
        }
        if (M[piv][piv].sign == 0) {
            if (require_spd) return 0;
            for (int i = k; i < d; i++) {
                for (int j = k; j < d; j++) {
                    if (M[i][j].sign != 0) return 0;
                }
            }
            break;
        }
        if (piv != k) {
            for (int j = 0; j < d; j++) {
                BigInt tmp = M[k][j]; M[k][j] = M[piv][j]; M[piv][j] = tmp;
            }
            for (int i = 0; i < d; i++) {
                BigInt tmp = M[i][k]; M[i][k] = M[i][piv]; M[i][piv] = tmp;
            }
        }
        BigInt dk = M[k][k];
        if (dk.sign <= 0) return 0;
        rank++;
        for (int i = k + 1; i < d; i++) {
            for (int j = i; j < d; j++) {
                BigInt p1, p2, diff, val;
                bi_mul(&p1, &dk, &M[i][j]);
                bi_mul(&p2, &M[i][k], &M[k][j]);
                bi_sub(&diff, &p1, &p2);
                bi_divexact(&val, &diff, &prev);
                M[i][j] = val;
                M[j][i] = val;
            }
        }
        prev = dk;
    }
    if (require_spd && rank != d) return 0;
    if (out_rank) *out_rank = rank;
    return 1;
}

/* =========================================================================
 * 4. Minimal Recursive-Descent JSON Parser (exact strings/ints/bools only)
 * ========================================================================= */
typedef enum { J_OBJ, J_ARR, J_STR, J_INT, J_BOOL, J_NULL } JType;

typedef struct JVal JVal;
struct JVal {
    JType type;
    char *str;
    int64_t ival;
    int bval;
    char **keys;
    JVal **vals;
    int len;
};

static const char *jp;
static void j_ws(void) { while (*jp == ' ' || *jp == '\n' || *jp == '\r' || *jp == '\t') jp++; }

static char *j_str_raw(void) {
    if (*jp != '"') { fprintf(stderr, "JSON expected '\"'\n"); exit(1); }
    jp++;
    const char *start = jp;
    while (*jp && *jp != '"') {
        if (*jp == '\\') jp++;
        jp++;
    }
    size_t len = (size_t)(jp - start);
    char *out = (char *)malloc(len + 1);
    memcpy(out, start, len);
    out[len] = '\0';
    if (*jp == '"') jp++;
    return out;
}

static JVal *j_parse(void) {
    j_ws();
    JVal *v = (JVal *)calloc(1, sizeof(JVal));
    if (*jp == '{') {
        v->type = J_OBJ;
        jp++;
        j_ws();
        int cap = 8;
        v->keys = (char **)malloc((size_t)cap * sizeof(char *));
        v->vals = (JVal **)malloc((size_t)cap * sizeof(JVal *));
        if (*jp == '}') { jp++; return v; }
        while (1) {
            j_ws();
            if (v->len == cap) {
                cap *= 2;
                v->keys = (char **)realloc(v->keys, (size_t)cap * sizeof(char *));
                v->vals = (JVal **)realloc(v->vals, (size_t)cap * sizeof(JVal *));
            }
            v->keys[v->len] = j_str_raw();
            j_ws();
            if (*jp != ':') { fprintf(stderr, "JSON expected ':'\n"); exit(1); }
            jp++;
            v->vals[v->len] = j_parse();
            v->len++;
            j_ws();
            if (*jp == '}') { jp++; return v; }
            if (*jp != ',') { fprintf(stderr, "JSON expected ','\n"); exit(1); }
            jp++;
        }
    } else if (*jp == '[') {
        v->type = J_ARR;
        jp++;
        j_ws();
        int cap = 8;
        v->vals = (JVal **)malloc((size_t)cap * sizeof(JVal *));
        if (*jp == ']') { jp++; return v; }
        while (1) {
            if (v->len == cap) {
                cap *= 2;
                v->vals = (JVal **)realloc(v->vals, (size_t)cap * sizeof(JVal *));
            }
            v->vals[v->len++] = j_parse();
            j_ws();
            if (*jp == ']') { jp++; return v; }
            if (*jp != ',') { fprintf(stderr, "JSON expected ','\n"); exit(1); }
            jp++;
        }
    } else if (*jp == '"') {
        v->type = J_STR;
        v->str = j_str_raw();
        return v;
    } else if (strncmp(jp, "true", 4) == 0) {
        v->type = J_BOOL; v->bval = 1; jp += 4; return v;
    } else if (strncmp(jp, "false", 5) == 0) {
        v->type = J_BOOL; v->bval = 0; jp += 5; return v;
    } else if (strncmp(jp, "null", 4) == 0) {
        v->type = J_NULL; jp += 4; return v;
    } else {
        v->type = J_INT;
        char *end = NULL;
        v->ival = strtoll(jp, &end, 10);
        jp = end;
        return v;
    }
}

static JVal *j_get(const JVal *obj, const char *key) {
    for (int i = 0; i < obj->len; i++) {
        if (strcmp(obj->keys[i], key) == 0) return obj->vals[i];
    }
    return NULL;
}

static void j_free(JVal *v) {
    if (!v) return;
    if (v->type == J_STR) free(v->str);
    if (v->type == J_OBJ) {
        for (int i = 0; i < v->len; i++) { free(v->keys[i]); j_free(v->vals[i]); }
        free(v->keys); free(v->vals);
    }
    if (v->type == J_ARR) {
        for (int i = 0; i < v->len; i++) j_free(v->vals[i]);
        free(v->vals);
    }
    free(v);
}

static void j_to_rat(BigRat *r, const JVal *v) {
    if (v->type == J_STR) br_parse(r, v->str);
    else if (v->type == J_INT) br_from_i64(r, v->ival, 1);
    else { fprintf(stderr, "Expected rational string or int\n"); exit(1); }
}

/* =========================================================================
 * 5. Exact Gram Matrix & Interpolation Helpers
 * ========================================================================= */
static void add_outer_sym(int d, BigRat S[MAX_DIM][MAX_DIM], const BigRat u[MAX_DIM],
                          const BigRat v[MAX_DIM], const BigRat *scale) {
    BigRat half, sc;
    br_from_i64(&half, 1, 2);
    br_mul(&sc, &half, scale);
    for (int a = 0; a < d; a++) {
        for (int b = 0; b < d; b++) {
            BigRat p1, p2, sum, term;
            br_mul(&p1, &u[a], &v[b]);
            br_mul(&p2, &v[a], &u[b]);
            br_add(&sum, &p1, &p2);
            br_mul(&term, &sc, &sum);
            br_add(&S[a][b], &S[a][b], &term);
        }
    }
}

static void add_outer_sq(int d, BigRat S[MAX_DIM][MAX_DIM], const BigRat u[MAX_DIM], const BigRat *scale) {
    for (int a = 0; a < d; a++) {
        if (u[a].num.sign == 0) continue;
        for (int b = 0; b < d; b++) {
            if (u[b].num.sign == 0) continue;
            BigRat p, term;
            br_mul(&p, &u[a], &u[b]);
            br_mul(&term, scale, &p);
            br_add(&S[a][b], &S[a][b], &term);
        }
    }
}

static void add_interp_scaled(int d, BigRat S[MAX_DIM][MAX_DIM],
                              const BigRat xi[MAX_DIM], const BigRat xj[MAX_DIM],
                              const BigRat gi[MAX_DIM], const BigRat gj[MAX_DIM],
                              const BigRat *mu, const BigRat *L, const BigRat *scale) {
    BigRat dx[MAX_DIM], dg[MAX_DIM];
    for (int a = 0; a < d; a++) {
        br_sub(&dx[a], &xi[a], &xj[a]);
        br_sub(&dg[a], &gi[a], &gj[a]);
    }
    BigRat half, lmm, c, neg1, two, s1, s2, s3, s4, tmp;
    br_from_i64(&half, 1, 2);
    br_from_i64(&neg1, -1, 1);
    br_from_i64(&two, 2, 1);
    br_sub(&lmm, L, mu);
    br_div(&c, &half, &lmm);

    br_mul(&s1, scale, &neg1);
    add_outer_sym(d, S, gj, dx, &s1);

    br_mul(&tmp, &c, &neg1);
    br_mul(&s2, scale, &tmp);
    add_outer_sq(d, S, dg, &s2);

    if (mu->num.sign != 0) {
        br_mul(&tmp, &c, mu);
        br_mul(&tmp, &tmp, L);
        br_mul(&tmp, &tmp, &neg1);
        br_mul(&s3, scale, &tmp);
        add_outer_sq(d, S, dx, &s3);

        br_mul(&tmp, &two, &c);
        br_mul(&tmp, &tmp, mu);
        br_mul(&s4, scale, &tmp);
        add_outer_sym(d, S, dg, dx, &s4);
    }
}

static void quad_pullback(int rows, int cols, BigRat out[MAX_DIM][MAX_DIM],
                          const BigRat U[MAX_DIM][MAX_DIM], const BigRat M[MAX_DIM][MAX_DIM]) {
    for (int a = 0; a < cols; a++) {
        for (int b = 0; b < cols; b++) {
            br_zero(&out[a][b]);
            for (int i = 0; i < rows; i++) {
                if (U[i][a].num.sign == 0) continue;
                for (int j = 0; j < rows; j++) {
                    if (U[j][b].num.sign == 0 || M[i][j].num.sign == 0) continue;
                    BigRat t1, t2;
                    br_mul(&t1, &U[i][a], &M[i][j]);
                    br_mul(&t2, &t1, &U[j][b]);
                    br_add(&out[a][b], &out[a][b], &t2);
                }
            }
        }
    }
}

/* =========================================================================
 * 6. Certificate Verifiers (All-N Lyapunov & Finite-N PEP)
 * ========================================================================= */
static int verify_all_n(const JVal *cert) {
    BigRat z, one, two, neg1;
    br_zero(&z); br_from_i64(&one, 1, 1); br_from_i64(&two, 2, 1); br_from_i64(&neg1, -1, 1);

    BigRat mu, alpha, beta, c1, cf_json, lam[6], pv[6], v[3];
    j_to_rat(&mu, j_get(cert, "mu"));
    j_to_rat(&alpha, j_get(cert, "alpha"));
    j_to_rat(&beta, j_get(cert, "beta"));
    j_to_rat(&c1, j_get(cert, "c_slope_exact"));
    j_to_rat(&cf_json, j_get(cert, "cf"));
    JVal *jlam = j_get(cert, "lam");
    JVal *jpv = j_get(cert, "p_vec");
    JVal *jv = j_get(cert, "v");
    for (int i = 0; i < 6; i++) j_to_rat(&lam[i], jlam->vals[i]);
    for (int i = 0; i < 6; i++) j_to_rat(&pv[i], jpv->vals[i]);
    for (int i = 0; i < 3; i++) j_to_rat(&v[i], jv->vals[i]);

    if (br_cmp(&mu, &one) >= 0 || alpha.num.sign <= 0 || beta.num.sign <= 0) return 0;
    for (int i = 0; i < 6; i++) if (lam[i].num.sign < 0) return 0;
    for (int i = 0; i < 3; i++) if (v[i].num.sign < 0) return 0;

    BigRat d01, d23, d45, t, f_sum, cf, vsum, c1_chk;
    br_sub(&d01, &lam[0], &lam[1]);
    br_sub(&d23, &lam[2], &lam[3]);
    br_sub(&d45, &lam[4], &lam[5]);
    br_mul(&t, &two, &d45);
    br_add(&f_sum, &d01, &d23);
    br_add(&f_sum, &f_sum, &t);
    br_add(&cf, &d01, &d45);
    if (!br_eq(&f_sum, &one) || !br_eq(&cf, &cf_json)) return 0;
    if (cf.num.sign < 0 || br_cmp(&cf, &one) > 0) return 0;

    br_add(&vsum, &v[0], &v[1]);
    br_add(&vsum, &vsum, &v[2]);
    br_mul(&c1_chk, &two, &vsum);
    if (!br_eq(&c1_chk, &c1)) return 0;

    static BigRat P[MAX_DIM][MAX_DIM], S_step[MAX_DIM][MAX_DIM], Qn[MAX_DIM][MAX_DIM];
    static BigRat Uk[MAX_DIM][MAX_DIM], Ukp1[MAX_DIM][MAX_DIM];
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            br_zero(&P[i][j]); br_zero(&S_step[i][j]); br_zero(&Uk[i][j]); br_zero(&Ukp1[i][j]);
        }
    int idx = 0;
    for (int i = 0; i < 3; i++)
        for (int j = i; j < 3; j++) { P[i][j] = pv[idx]; P[j][i] = pv[idx]; idx++; }

    Uk[0][0] = one; Uk[1][1] = one; Uk[2][2] = one;
    Ukp1[0][0] = beta; br_mul(&Ukp1[0][2], &neg1, &alpha); Ukp1[1][2] = one; Ukp1[2][3] = one;

    quad_pullback(3, 4, S_step, Uk, P);
    quad_pullback(3, 4, Qn, Ukp1, P);
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            br_sub(&S_step[i][j], &S_step[i][j], &Qn[i][j]);

    BigRat X[3][MAX_DIM], G[3][MAX_DIM];
    for (int k = 0; k < 3; k++)
        for (int a = 0; a < 4; a++) { br_zero(&X[k][a]); br_zero(&G[k][a]); }
    X[0][0] = neg1;
    X[2][0] = beta; br_mul(&X[2][2], &neg1, &alpha);
    G[0][1] = one; G[1][2] = one; G[2][3] = one;

    const int pairs[6][2] = {{0,1},{1,0},{1,2},{2,1},{0,2},{2,0}};
    for (int r = 0; r < 6; r++) {
        if (lam[r].num.sign != 0) {
            BigRat nl;
            br_mul(&nl, &neg1, &lam[r]);
            add_interp_scaled(4, S_step, X[pairs[r][0]], X[pairs[r][1]],
                              G[pairs[r][0]], G[pairs[r][1]], &mu, &one, &nl);
        }
    }
    for (int j = 0; j < 3; j++) {
        if (v[j].num.sign != 0) {
            BigRat nv;
            br_mul(&nv, &neg1, &v[j]);
            add_outer_sq(4, S_step, G[j], &nv);
        }
    }

    int rk = 0;
    if (!verify_psd_bareiss(3, P, 1, &rk)) return 0;
    if (!verify_psd_bareiss(4, S_step, 1, &rk)) return 0;

    /* Boundary 2x2 S_init */
    const JVal *bnd = j_get(cert, "boundary");
    BigRat alpha0, c_g0, c_g1, w0_eff, w1_eff, c0_no, c0_w;
    j_to_rat(&alpha0, j_get(bnd, "alpha0"));
    j_to_rat(&c_g0, j_get(bnd, "c_g0"));
    j_to_rat(&c_g1, j_get(bnd, "c_g1"));
    j_to_rat(&w0_eff, j_get(bnd, "w0_eff"));
    j_to_rat(&w1_eff, j_get(bnd, "w1_eff"));
    j_to_rat(&c0_no, j_get(bnd, "c0_no_lb"));
    j_to_rat(&c0_w, j_get(bnd, "c0_with_lb"));

    static BigRat U1[MAX_DIM][MAX_DIM], Qu1[MAX_DIM][MAX_DIM], A01[MAX_DIM][MAX_DIM], S_init[MAX_DIM][MAX_DIM];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 2; j++) br_zero(&U1[i][j]);
    br_mul(&U1[0][0], &neg1, &alpha0);
    U1[1][0] = one; U1[2][1] = one;
    quad_pullback(3, 2, Qu1, U1, P);

    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++) br_zero(&A01[i][j]);
    BigRat x0[MAX_DIM], x1[MAX_DIM], g0[MAX_DIM], g1[MAX_DIM];
    br_zero(&x0[0]); br_zero(&x0[1]);
    br_mul(&x1[0], &neg1, &alpha0); br_zero(&x1[1]);
    g0[0] = one; br_zero(&g0[1]);
    br_zero(&g1[0]); g1[1] = one;
    BigRat omcf;
    br_sub(&omcf, &one, &cf);
    add_interp_scaled(2, A01, x0, x1, g0, g1, &mu, &one, &omcf);

    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++) {
            BigRat m;
            br_add(&m, &A01[i][j], &Qu1[i][j]);
            br_mul(&S_init[i][j], &neg1, &m);
        }
    br_add(&S_init[0][0], &S_init[0][0], &c_g0);
    br_add(&S_init[1][1], &S_init[1][1], &c_g1);

    if (!verify_psd_bareiss(2, S_init, 1, &rk)) return 0;

    BigRat chk;
    br_sub(&chk, &v[0], &c_g0);
    if (!br_eq(&chk, &w0_eff) || w0_eff.num.sign < 0) return 0;
    br_add(&chk, &v[0], &v[1]);
    br_sub(&chk, &chk, &c_g1);
    if (!br_eq(&chk, &w1_eff) || w1_eff.num.sign < 0) return 0;

    /* N=2 has only one telescoping step: v[0] from step k=2 cannot contribute to ||g_1||^2. */
    if (br_cmp(&v[1], &c_g1) < 0 || c1.num.sign <= 0) {
        fprintf(stderr, "ERROR: Invalid N=2 weight or denominator (v[1] < c_g1 or c1 <= 0)\n");
        return 0;
    }
    br_mul(&chk, &two, &c1);
    br_add(&chk, &chk, &c0_no);
    if (chk.num.sign <= 0) {
        fprintf(stderr, "ERROR: Invalid N=2 weight or denominator (c0_no_lb + 2*c1 <= 0)\n");
        return 0;
    }

    BigRat sumg, t2, c0_chk;
    br_add(&sumg, &c_g0, &c_g1);
    br_mul(&t2, &two, &sumg);
    br_add(&c0_chk, &c1, &t2);
    br_mul(&c0_chk, &neg1, &c0_chk);
    if (!br_eq(&c0_chk, &c0_no)) return 0;
    br_add(&c0_chk, &c0_no, &one);
    if (!br_eq(&c0_chk, &c0_w)) return 0;

    /* Exact rational GD dominance across ALL 4 regimes mu in {-1, -1/2, -1/4, -1/10}:
     * 1. First branch h in (0, 1] of Rotaru-Glineur-Patrinos Thm 2.4:
     *    2*h + mu*h^2/(1 - mu) <= 2 + mu/(1 - mu) < c1.
     * 2. Second branch h in [1, 2) (and all h >= 0 with 2 - (1 + mu)*h > 0):
     *    c1*(2 - (1 + mu)*h) - h*(4 - 2*(1 + mu)*h + mu*h^2)
     *      = (-mu*h + r)*(h - h0)^2 + s*h + t > 0 with r > 0, s >= 0, t > 0. */
    BigRat mu_m1_2, mu_m1_4, mu_m1_10, h0;
    br_from_i64(&mu_m1_2, -1, 2);
    br_from_i64(&mu_m1_4, -1, 4);
    br_from_i64(&mu_m1_10, -1, 10);
    if (br_cmp(&mu, &neg1) < 0 || mu.num.sign >= 0) return 0;

    BigRat one_minus_mu, branch1_max, mu_div;
    br_sub(&one_minus_mu, &one, &mu);
    br_div(&mu_div, &mu, &one_minus_mu);
    br_add(&branch1_max, &two, &mu_div);
    if (br_cmp(&c1, &branch1_max) <= 0) {
        fprintf(stderr, "ERROR: Failed first-branch GD slope dominance\n");
        return 0;
    }

    if (br_eq(&mu, &neg1)) {
        br_from_i64(&h0, 2887, 2500);
        BigRat c1sq, thr;
        br_mul(&c1sq, &c1, &c1);
        br_from_i64(&thr, 64, 27);
        if (br_cmp(&c1sq, &thr) <= 0) return 0;
    } else if (br_eq(&mu, &mu_m1_2)) {
        br_from_i64(&h0, 63, 50);
    } else if (br_eq(&mu, &mu_m1_4)) {
        br_from_i64(&h0, 691, 500);
    } else if (br_eq(&mu, &mu_m1_10)) {
        br_from_i64(&h0, 194, 125);
    } else {
        fprintf(stderr, "ERROR: Unconfigured mu regime for exact GD slope check\n");
        return 0;
    }

    BigRat opm, four, r_sos, s_sos, t_sos, h0sq, tmp1, tmp2, tmp3;
    br_add(&opm, &one, &mu);
    br_from_i64(&four, 4, 1);
    br_mul(&h0sq, &h0, &h0);

    /* r = 2*(1 + mu) - 2*mu*h0 */
    br_mul(&tmp1, &two, &opm);
    br_mul(&tmp2, &two, &mu);
    br_mul(&tmp2, &tmp2, &h0);
    br_sub(&r_sos, &tmp1, &tmp2);

    /* s = -(4 + c1*(1 + mu)) + mu*h0^2 + 2*r*h0 */
    br_mul(&tmp1, &c1, &opm);
    br_add(&tmp1, &four, &tmp1);
    br_mul(&tmp1, &neg1, &tmp1);
    br_mul(&tmp2, &mu, &h0sq);
    br_mul(&tmp3, &two, &r_sos);
    br_mul(&tmp3, &tmp3, &h0);
    br_add(&s_sos, &tmp1, &tmp2);
    br_add(&s_sos, &s_sos, &tmp3);

    /* t = 2*c1 - r*h0^2 */
    br_mul(&tmp1, &two, &c1);
    br_mul(&tmp2, &r_sos, &h0sq);
    br_sub(&t_sos, &tmp1, &tmp2);

    /* Verify degree-3 polynomial identity at 4 exact points h = 0, 1, 2, 3 */
    for (int hi = 0; hi <= 3; hi++) {
        BigRat hv, h2, h3, lhs, rhs, a1, a2, a3, a4, dm, dmsq;
        br_from_i64(&hv, hi, 1);
        br_mul(&h2, &hv, &hv);
        br_mul(&h3, &h2, &hv);

        /* lhs = -mu*h^3 + 2*(1+mu)*h^2 - (4 + c1*(1+mu))*h + 2*c1 */
        br_mul(&a1, &neg1, &mu);
        br_mul(&a1, &a1, &h3);
        br_mul(&a2, &two, &opm);
        br_mul(&a2, &a2, &h2);
        br_mul(&a3, &c1, &opm);
        br_add(&a3, &four, &a3);
        br_mul(&a3, &a3, &hv);
        br_mul(&a4, &two, &c1);
        br_add(&lhs, &a1, &a2);
        br_sub(&lhs, &lhs, &a3);
        br_add(&lhs, &lhs, &a4);

        /* rhs = (-mu*h + r)*(h - h0)^2 + s*h + t */
        br_mul(&a1, &neg1, &mu);
        br_mul(&a1, &a1, &hv);
        br_add(&a1, &a1, &r_sos);
        br_sub(&dm, &hv, &h0);
        br_mul(&dmsq, &dm, &dm);
        br_mul(&a2, &a1, &dmsq);
        br_mul(&a3, &s_sos, &hv);
        br_add(&rhs, &a2, &a3);
        br_add(&rhs, &rhs, &t_sos);

        if (!br_eq(&lhs, &rhs)) {
            fprintf(stderr, "ERROR: Cubic SOS identity mismatch\n");
            return 0;
        }
    }
    if (r_sos.num.sign <= 0 || s_sos.num.sign < 0 || t_sos.num.sign <= 0) {
        fprintf(stderr, "ERROR: Cubic SOS positivity failed\n");
        return 0;
    }
    return 1;
}

static int verify_finite_n(const JVal *cert, int *out_rank, int *out_dim) {
    BigRat z, one, neg1;
    br_zero(&z); br_from_i64(&one, 1, 1); br_from_i64(&neg1, -1, 1);

    const char *frontier = j_get(cert, "frontier")->str;
    const char *metric = j_get(cert, "metric")->str;
    int N = (int)j_get(cert, "N")->ival;
    BigRat L, mu, rho;
    if (j_get(cert, "L")) j_to_rat(&L, j_get(cert, "L")); else L = one;
    j_to_rat(&mu, j_get(cert, "mu"));
    j_to_rat(&rho, j_get(cert, "rho"));
    if (L.num.sign <= 0 || br_cmp(&mu, &L) >= 0 || rho.num.sign <= 0) return 0;

    static BigRat X[MAX_DIM][MAX_DIM], G[MAX_DIM][MAX_DIM];
    for (int i = 0; i < MAX_DIM; i++)
        for (int j = 0; j < MAX_DIM; j++) { br_zero(&X[i][j]); br_zero(&G[i][j]); }

    int has_star = 0, n_pts = 0, d = 0;
    const JVal *params = j_get(cert, "params");

    if (strcmp(frontier, "convex_gd") == 0) {
        has_star = 1; n_pts = N + 2; d = N + 2;
        X[0][0] = one;
        const JVal *jh = j_get(params, "h");
        for (int k = 0; k < N; k++) {
            BigRat hk; j_to_rat(&hk, jh->vals[k]);
            for (int a = 0; a < d; a++) X[k + 1][a] = X[k][a];
            br_sub(&X[k + 1][k + 1], &X[k + 1][k + 1], &hk);
        }
        for (int k = 0; k <= N; k++) G[k][k + 1] = one;
    } else if (strcmp(frontier, "convex_hb") == 0) {
        has_star = 1; n_pts = N + 2; d = N + 2;
        X[0][0] = one;
        for (int k = 0; k <= N; k++) G[k][k + 1] = one;
        const JVal *ja = j_get(params, "alpha");
        const JVal *jb = j_get(params, "beta");
        if (N >= 1) {
            BigRat a0; j_to_rat(&a0, ja->vals[0]);
            for (int a = 0; a < d; a++) X[1][a] = X[0][a];
            br_sub(&X[1][1], &X[1][1], &a0);
        }
        for (int k = 1; k < N; k++) {
            BigRat ak, bk, opb;
            j_to_rat(&ak, ja->vals[k]);
            j_to_rat(&bk, jb->vals[k - 1]);
            br_add(&opb, &one, &bk);
            for (int a = 0; a < d; a++) {
                BigRat t1, t2;
                br_mul(&t1, &opb, &X[k][a]);
                br_mul(&t2, &bk, &X[k - 1][a]);
                br_sub(&X[k + 1][a], &t1, &t2);
            }
            br_sub(&X[k + 1][k + 1], &X[k + 1][k + 1], &ak);
        }
    } else if (strcmp(frontier, "nonconvex_gd") == 0) {
        has_star = 0; n_pts = N + 1; d = N + 1;
        for (int k = 0; k <= N; k++) G[k][k] = one;
        const JVal *jh = j_get(params, "h");
        for (int k = 0; k < N; k++) {
            BigRat hk; j_to_rat(&hk, jh->vals[k]);
            for (int a = 0; a < d; a++) X[k + 1][a] = X[k][a];
            br_sub(&X[k + 1][k], &X[k + 1][k], &hk);
        }
    } else if (strcmp(frontier, "nonconvex_hb") == 0) {
        has_star = 0; n_pts = N + 1; d = N + 1;
        for (int k = 0; k <= N; k++) G[k][k] = one;
        const JVal *ja = j_get(params, "alpha");
        const JVal *jb = j_get(params, "beta");
        if (N >= 1) {
            BigRat a0; j_to_rat(&a0, ja->vals[0]);
            br_mul(&X[1][0], &neg1, &a0);
        }
        for (int k = 1; k < N; k++) {
            BigRat ak, bk, opb;
            j_to_rat(&ak, ja->vals[k]);
            j_to_rat(&bk, jb->vals[k - 1]);
            br_add(&opb, &one, &bk);
            for (int a = 0; a < d; a++) {
                BigRat t1, t2;
                br_mul(&t1, &opb, &X[k][a]);
                br_mul(&t2, &bk, &X[k - 1][a]);
                br_sub(&X[k + 1][a], &t1, &t2);
            }
            br_sub(&X[k + 1][k], &X[k + 1][k], &ak);
        }
    } else {
        return 0;
    }

    BigRat nu_lb[MAX_DIM], tau_w[MAX_DIM], f_res[MAX_DIM];
    for (int k = 0; k <= N; k++) { br_zero(&nu_lb[k]); br_zero(&tau_w[k]); br_zero(&f_res[k]); }
    const JVal *jnu = j_get(cert, "nu_lb");
    if (jnu) {
        if (jnu->len != N + 1) return 0;
        for (int k = 0; k <= N; k++) {
            j_to_rat(&nu_lb[k], jnu->vals[k]);
            if (nu_lb[k].num.sign < 0) return 0;
        }
    }
    int use_lb = 1;
    const JVal *julb = j_get(cert, "use_descent_lower_bound");
    if (julb) use_lb = julb->bval;

    int is_ming = (strcmp(metric, "nc_ming_from_f") == 0 || strcmp(metric, "ming_from_f") == 0);
    if (is_ming) {
        const JVal *jtw = j_get(cert, "tau_weights");
        if (!jtw || jtw->len != N + 1) return 0;
        BigRat twsum; br_zero(&twsum);
        for (int k = 0; k <= N; k++) {
            j_to_rat(&tau_w[k], jtw->vals[k]);
            if (tau_w[k].num.sign < 0) return 0;
            br_add(&twsum, &twsum, &tau_w[k]);
        }
        if (!br_eq(&twsum, &one)) return 0;
    }

    if (strcmp(metric, "f_from_f") == 0 || strcmp(metric, "g_from_f") == 0 || is_ming)
        br_add(&f_res[0], &f_res[0], &rho);
    if (strcmp(metric, "f_from_x") == 0 || strcmp(metric, "f_from_f") == 0)
        br_sub(&f_res[N], &f_res[N], &one);

    const JVal *jlam = j_get(cert, "lam");
    for (int idx = 0; idx < jlam->len; idx++) {
        int i = (int)jlam->vals[idx]->vals[0]->ival;
        int j = (int)jlam->vals[idx]->vals[1]->ival;
        BigRat v; j_to_rat(&v, jlam->vals[idx]->vals[2]);
        if (i == j || i < 0 || i >= n_pts || j < 0 || j >= n_pts || v.num.sign < 0) return 0;
        if (i <= N) br_sub(&f_res[i], &f_res[i], &v);
        if (j <= N) br_add(&f_res[j], &f_res[j], &v);
    }
    if (!has_star) {
        for (int k = 0; k <= N; k++) br_sub(&f_res[k], &f_res[k], &nu_lb[k]);
    }
    for (int k = 0; k <= N; k++) if (f_res[k].num.sign != 0) return 0;

    static BigRat S[MAX_DIM][MAX_DIM];
    for (int i = 0; i < d; i++)
        for (int j = 0; j < d; j++) br_zero(&S[i][j]);

    if (strcmp(metric, "f_from_x") == 0 || strcmp(metric, "g_from_x") == 0 || strcmp(metric, "x_from_x") == 0)
        add_outer_sq(d, S, X[0], &rho);
    else if (strcmp(metric, "g_from_g") == 0)
        add_outer_sq(d, S, G[0], &rho);

    if (strcmp(metric, "g_from_x") == 0 || strcmp(metric, "g_from_f") == 0 || strcmp(metric, "g_from_g") == 0)
        add_outer_sq(d, S, G[N], &neg1);
    else if (strcmp(metric, "x_from_x") == 0)
        add_outer_sq(d, S, X[N], &neg1);
    else if (is_ming) {
        for (int k = 0; k <= N; k++) {
            if (tau_w[k].num.sign != 0) {
                BigRat nw; br_mul(&nw, &neg1, &tau_w[k]);
                add_outer_sq(d, S, G[k], &nw);
            }
        }
    }

    for (int idx = 0; idx < jlam->len; idx++) {
        int i = (int)jlam->vals[idx]->vals[0]->ival;
        int j = (int)jlam->vals[idx]->vals[1]->ival;
        BigRat v; j_to_rat(&v, jlam->vals[idx]->vals[2]);
        if (v.num.sign != 0) {
            BigRat nv; br_mul(&nv, &neg1, &v);
            add_interp_scaled(d, S, X[i], X[j], G[i], G[j], &mu, &L, &nv);
        }
    }
    if (!has_star && use_lb) {
        BigRat half, inv2L;
        br_from_i64(&half, 1, 2);
        br_div(&inv2L, &half, &L);
        for (int k = 0; k <= N; k++) {
            if (nu_lb[k].num.sign != 0) {
                BigRat sc; br_mul(&sc, &nu_lb[k], &inv2L);
                add_outer_sq(d, S, G[k], &sc);
            }
        }
    }

    int rk = 0;
    if (!verify_psd_bareiss(d, S, 0, &rk)) return 0;
    *out_rank = rk;
    *out_dim = d;
    return 1;
}

static int cmp_strp(const void *a, const void *b) {
    const char *sa = *(const char *const *)a;
    const char *sb = *(const char *const *)b;
    return strcmp(sa, sb);
}

int main(int argc, char **argv) {
    const char *dir_path = (argc >= 2) ? argv[1] : "data";
    DIR *dir = opendir(dir_path);
    if (!dir) { fprintf(stderr, "Cannot open directory %s\n", dir_path); return 1; }

    char *names[128];
    int nfiles = 0;
    struct dirent *ent;
    while ((ent = readdir(dir)) != NULL) {
        size_t len = strlen(ent->d_name);
        if (len > 5 && strcmp(ent->d_name + len - 5, ".json") == 0) {
            names[nfiles++] = strdup(ent->d_name);
        }
    }
    closedir(dir);
    qsort(names, (size_t)nfiles, sizeof(char *), cmp_strp);

    int n_all = 0, n_fin = 0;
    for (int i = 0; i < nfiles; i++) {
        char path[1024];
        snprintf(path, sizeof(path), "%s/%s", dir_path, names[i]);
        FILE *fp = fopen(path, "rb");
        if (!fp) { fprintf(stderr, "Cannot open %s\n", path); return 1; }
        fseek(fp, 0, SEEK_END);
        long sz = ftell(fp);
        fseek(fp, 0, SEEK_SET);
        char *buf = (char *)malloc((size_t)sz + 1);
        if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { fprintf(stderr, "Read error\n"); return 1; }
        buf[sz] = '\0';
        fclose(fp);

        jp = buf;
        JVal *cert = j_parse();
        const char *kind = j_get(cert, "kind")->str;
        int ok = 0;
        if (strcmp(kind, "all_n_lyapunov") == 0) {
            ok = verify_all_n(cert);
            n_all++;
            printf("  [%s] %-36s ALL-N SPD(3,4,2) Exact Bareiss\n", ok ? "PASS" : "FAIL", names[i]);
        } else if (strcmp(kind, "finite_n_pep") == 0) {
            int rk = 0, dm = 0;
            ok = verify_finite_n(cert, &rk, &dm);
            n_fin++;
            printf("  [%s] %-36s FINITE-N PSD(rank=%d/%d) Exact Bareiss\n", ok ? "PASS" : "FAIL", names[i], rk, dm);
        }
        j_free(cert);
        free(buf);
        free(names[i]);
        if (!ok) return 1;
    }

    printf("[C99 ZERO-FLOAT BigInt+Bareiss] PASS: %d All-N Lyapunov + %d Finite-N PEP = %d/46 verified.\n",
           n_all, n_fin, n_all + n_fin);
    return (n_all == 5 && n_fin == 41) ? 0 : 1;
}
