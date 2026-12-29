/* Extract the producing opcode of each claim in an already checked trace. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(void)
{
    size_t cap = 0;
    char *line = NULL;
    int pending = 0;
    for (;;) {
        ssize_t n = getline(&line, &cap, stdin);
        if (n < 0) break;
        if (n < 2 || line[n-1] != '\n') return 1;
        if (strchr("RUBEFPVZSTXCDA", line[0])) {
            if (pending && pending != 'C') return 1;
            pending = line[0];
        } else if (line[0] == 't') {
            if (!pending || putchar(pending) == EOF) return 1;
            pending = 0;
        }
    }
    free(line);
    return !feof(stdin) || ferror(stdin) || (pending && pending != 'C')
           || fflush(stdout) || ferror(stdout);
}
