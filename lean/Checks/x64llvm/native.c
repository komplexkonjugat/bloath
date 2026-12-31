#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint32_t probe(void *, uint32_t, uint32_t, uint32_t, uint32_t);

static void *symbol(void *file, const char *name) {
    void *p = dlsym(file, name);
    if (!p) {
        fprintf(stderr, "missing export: %s\n", name);
        exit(1);
    }
    return p;
}

int main(int argc, char **argv) {
    if (argc < 7 || (argc - 2) % 5) return 1;
    void *file = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!file) {
        fprintf(stderr, "%s\n", dlerror());
        return 1;
    }
    void *get = symbol(file, "blood_last_trap_code");
    for (int i = 2; i < argc; i += 5) {
        uint32_t out = probe(symbol(file, argv[i]), strtoul(argv[i+1], NULL, 10),
            strtoul(argv[i+2], NULL, 10), strtoul(argv[i+3], NULL, 10),
            strtoul(argv[i+4], NULL, 10));
        uint32_t code = probe(get, 0, 0, 0, 0);
        printf("%u %u\n", out, code);
    }
    return dlclose(file) != 0;
}
