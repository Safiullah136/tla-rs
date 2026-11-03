// LD_PRELOAD malloc/free/realloc counter; prints totals at exit to stderr
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdatomic.h>
extern void *__libc_malloc(size_t); extern void __libc_free(void *); extern void *__libc_realloc(void *, size_t);
extern void *__libc_calloc(size_t, size_t); extern void *__libc_memalign(size_t, size_t);
static atomic_long nm, nf, nr, nc, na;
void *malloc(size_t n) { atomic_fetch_add_explicit(&nm, 1, memory_order_relaxed); return __libc_malloc(n); }
void free(void *p) { if (p) atomic_fetch_add_explicit(&nf, 1, memory_order_relaxed); __libc_free(p); }
void *realloc(void *p, size_t n) { atomic_fetch_add_explicit(&nr, 1, memory_order_relaxed); return __libc_realloc(p, n); }
void *calloc(size_t a, size_t b) { atomic_fetch_add_explicit(&nc, 1, memory_order_relaxed); return __libc_calloc(a, b); }
int posix_memalign(void **r, size_t al, size_t n) { atomic_fetch_add_explicit(&na, 1, memory_order_relaxed); *r = __libc_memalign(al, n); return *r ? 0 : 12; }
__attribute__((destructor)) static void fin(void) { fprintf(stderr, "MCOUNT malloc=%ld free=%ld realloc=%ld calloc=%ld memalign=%ld\n", (long)nm, (long)nf, (long)nr, (long)nc, (long)na); }
