SHELL := /bin/bash
CC := gcc
CFLAGS := -O3 -Wall -Wextra -Werror
.PHONY: all setup reference check test prove machine semantic benchmark profile fermat audit replay clean
all: check
setup:
	scripts/setup.sh all
reference:
	scripts/setup.sh reference

build:
	mkdir -p $@
build/walk.o: src/walk.S | build
	$(CC) -c -o $@ $<
build/table.bin: src/table.py | build
	python3 $< $@
build/code.o: build/walk.o
	objcopy --rename-section .text=.ht_code,alloc,load,readonly,code,contents $< $@
build/slice: src/launch.c src/data.S build/code.o build/table.bin
	$(CC) $(CFLAGS) -o $@ src/launch.c src/data.S build/code.o
check: build/slice
	objcopy -O binary -j .text build/walk.o build/proved.bin
	objcopy -O binary -j .ht_code $< build/code.bin
	objcopy -O binary -j .ht_table $< build/data.bin
	cmp build/proved.bin build/code.bin
	cmp build/table.bin build/data.bin
	sha256sum build/{slice,walk.o,code.bin,table.bin}
test: check
	python3 tests/test.py
machine: check
	scripts/prove.sh machine
semantic:
	scripts/prove.sh semantic
audit:
	! grep -En '\b(new_axiom|mk_thm|CHEAT_TAC|admit|sorry|Obj\.magic)\b' proof/*.ml
prove: audit semantic machine
build/measure: benchmark/measure.c | build
	$(CC) $(CFLAGS) -o $@ $<
benchmark: check build/measure
	CPU=$${CPU:-18} python3 benchmark/run.py build/holtrace-20261122/holtrace-verify build/{prime,hol_lib,multi}.50 >build/reference.json
	python3 benchmark/shared.py
profile:
	benchmark/profile.sh >build/profile.txt
fermat:
	taskset -c 1-16 scripts/fermat.sh
replay:
	scripts/replay.sh
clean:
	rm -f build/{slice,*.bin,walk.o,code.o}
