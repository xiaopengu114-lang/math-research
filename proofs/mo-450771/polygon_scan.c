/* Independent bit-parallel exhaustive residue sieve for 3 <= r <= n*n.
   Every set bit denotes an exact residue-class test; Python subsequently
   checks the surviving discriminants using arbitrary-precision integers. */
/* Minimal C declarations also permit compilation with the Lean distribution's
   bundled clang, whose Windows sysroot has no standard C header files. */
typedef unsigned long long uint64_t;
typedef _Bool bool;
#define true 1
#define false 0
extern int printf(const char *, ...);
extern int fflush(void *);
extern int atoi(const char *);
extern void abort(void);

enum { NUM = 28, MASKS = 8, CAP = 10000 };
static unsigned qs[NUM], facts[NUM];
static unsigned char squares[NUM][CAP];
static uint64_t windows[MASKS][CAP];
static unsigned char row[CAP];
static uint64_t packed[CAP];

static bool prime(unsigned p) {
    for (unsigned d = 2; d*d <= p; ++d) if (p%d == 0) return false;
    return p >= 2;
}

static void init(void) {
    unsigned i = 0;
    for (unsigned q = 8001; i < NUM; ++q) if (prime(q)) {
        if (q >= CAP) abort();
        qs[i] = q;
        facts[i] = 1;
        for (unsigned a = 0; a < q; ++a) squares[i][a*a%q] = 1;
        ++i;
    }
}

/* window[j] has bits for r=64*j,...,64*j+63 modulo q. */
static void prepare(unsigned i) {
    unsigned q = qs[i], b = 8*facts[i]%q;
    unsigned d = (q - 2*b%q)%q;
    unsigned delta = (1+b)%q;
    for (unsigned r = 0; r < q; ++r) {
        row[r] = squares[i][d];
        d += delta;
        if (d >= q) d -= q;
        delta += 2;
        if (delta >= q) delta -= q;
    }
    uint64_t v = 0;
    for (unsigned bit = 0; bit < 64; ++bit) v |= (uint64_t)row[bit] << bit;
    unsigned next = 64;
    for (unsigned r = 0; r < q; ++r) {
        packed[r] = v;
        v = (v >> 1) | ((uint64_t)row[next] << 63);
        if (++next == q) next = 0;
    }
    unsigned offset = 0;
    for (unsigned j = 0; j < q; ++j) {
        windows[i][j] = packed[offset];
        offset += 64;
        if (offset >= q) offset -= q;
    }
}

static bool survives(unsigned r) {
    for (unsigned i = MASKS; i < NUM; ++i) {
        unsigned q = qs[i], s = r%q;
        unsigned d = (s*s + 8*facts[i]*((s+q-2)%q))%q;
        if (!squares[i][d]) return false;
    }
    return true;
}

int main(int argc, char **argv) {
    unsigned limit = argc > 1 ? (unsigned)atoi(argv[1]) : 7000;
    if (limit > 8000 || limit < 3) return 2;
    init();
    uint64_t count = 0, candidates = 0;
    for (unsigned n = 1; n < limit; ++n) {
        for (unsigned i = 0; i < NUM; ++i) facts[i] = facts[i]*n%qs[i];
        if (n < 2) continue;
        unsigned maximum = n*n;
        count += maximum - 2;
        for (unsigned i = 0; i < MASKS; ++i) prepare(i);
        unsigned p0=0,p1=0,p2=0,p3=0,p4=0,p5=0,p6=0,p7=0;
        for (unsigned block = 0; block <= maximum/64; ++block) {
            uint64_t mask = windows[0][p0] & windows[1][p1] & windows[2][p2] & windows[3][p3]
                          & windows[4][p4] & windows[5][p5] & windows[6][p6] & windows[7][p7];
            while (mask) {
                unsigned bit = (unsigned)__builtin_ctzll(mask);
                mask &= mask-1;
                unsigned r = 64*block+bit;
                if (r >= 3 && r <= maximum && survives(r)) {
                    printf("candidate %u %u\n",n,r);
                    ++candidates;
                }
            }
            if (++p0==qs[0]) p0=0;
            if (++p1==qs[1]) p1=0;
            if (++p2==qs[2]) p2=0;
            if (++p3==qs[3]) p3=0;
            if (++p4==qs[4]) p4=0;
            if (++p5==qs[5]) p5=0;
            if (++p6==qs[6]) p6=0;
            if (++p7==qs[7]) p7=0;
        }
        if (n%500==0) { printf("through %u\n",n); fflush((void *)0); }
    }
    printf("pairs %llu, candidates %llu\n",count,candidates);
    return 0;
}
