#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t invoke(void *, uint64_t, uint64_t, uint64_t);

static void *symbol(void *file, const char *name) {
    void *p = dlsym(file, name);
    if (!p) {
        fprintf(stderr, "missing export: %s\n", name);
        exit(1);
    }
    return p;
}

int main(int argc, char **argv) {
    if (argc < 6 || (argc - 2) % 4) return 1;
    void *file = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!file) {
        fprintf(stderr, "%s\n", dlerror());
        return 1;
    }
    void *get = symbol(file, "blood_last_trap_code");
    const uint32_t original[] = {2, 4, 4, 9, 17, UINT32_MAX};
    uint32_t words[sizeof original / sizeof *original];
    memcpy(words, original, sizeof words);
    for (int i = 2; i < argc; i += 4) {
        uint64_t a = strtoull(argv[i+1], NULL, 10);
        uint64_t b = strtoull(argv[i+2], NULL, 10);
        uint64_t c = strtoull(argv[i+3], NULL, 10);
        if (!strcmp(argv[i], "search")) {
            if (b > sizeof words / sizeof *words) return 1;
            a = b ? (uintptr_t)words : 0;
        }
        uint64_t out = invoke(symbol(file, argv[i]), a, b, c);
        uint32_t code = invoke(get, 0, 0, 0);
        if (memcmp(words, original, sizeof words)) return 1;
        printf("%" PRIu64 " %" PRIu32 "\n", out, code);
    }
    return dlclose(file) != 0;
}
