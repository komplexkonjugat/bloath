#include <dlfcn.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <xmmintrin.h>

extern uint64_t probe(void *, const uint64_t *, int);
extern void extrema(uint64_t, uint64_t *);

static void *symbol(void *file, const char *name) {
    void *p = dlsym(file, name);
    if (!p) {
        fprintf(stderr, "missing export: %s\n", name);
        exit(1);
    }
    return p;
}

int main(int argc, char **argv) {
    if (argc < 12 || (argc - 2) % 10) return 1;
    void *file = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!file) {
        fprintf(stderr, "%s\n", dlerror());
        return 1;
    }
    void *get = symbol(file, "blood_last_trap_code");
    _mm_setcsr(0x1f80);
    /* A reduction following MIN/MAX could conceal premature quieting.
       Observe each instruction directly, before doing any arithmetic. */
    const uint64_t sn = UINT64_C(0x7ff000007f800042);
    uint64_t lanes[4];
    extrema(sn, lanes);
    if (lanes[0] != (uint32_t)sn || lanes[1] != (uint32_t)sn ||
        lanes[2] != sn || lanes[3] != sn) return 2;
    for (int i = 2; i < argc; i += 10) {
        uint64_t args[8];
        for (int j = 0; j < 8; ++j) args[j] = strtoull(argv[i+2+j], NULL, 10);
        _mm_setcsr(0x1f80);
        uint64_t out = probe(symbol(file, argv[i]), args, atoi(argv[i+1]));
        if ((_mm_getcsr() & ~63u) != 0x1f80) return 3;
        uint32_t code = probe(get, args, 0);
        printf("%" PRIu64 " %" PRIu32 "\n", out, code);
    }
    return dlclose(file) != 0;
}
