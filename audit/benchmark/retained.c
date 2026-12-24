/* Run the pinned untrusted pruner as usual. On success save the original
   theorem-slot membership in order, for offline accounting only. */
#define main run_pruner
#include "holtrace-prune.c"
#undef main

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    const char *path = argv[1];
    FILE *f = fopen(path, "wbx");
    if (!f) { perror(path); return 1; }
    if (run_pruner(argc-1, argv+1)) return 1;
    num next = 0;
    for (num i = 0; i < oldthmid; ++i) {
        num keep = vector_bit_read(&wantthm,i) != 0;
        if (vector_num_read(&thm2data,i) != (keep ? next++ : -1)) return 1;
        if (fputc((int)keep,f) == EOF) return 1;
    }
    fprintf(stderr, "retained %lld of %lld\n",next,oldthmid);
    return next != newthmid || fclose(f) != 0;
}
