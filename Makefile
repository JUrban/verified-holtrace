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
build/digits.bin: src/digits.py | build
	python3 $< $@
build/scan.o: src/scan.S | build
	$(CC) -c -o $@ $<
build/scan.so: build/scan.o build/digits.bin src/digits.S
	$(CC) -shared -nostdlib -o $@ build/scan.o src/digits.S
check: build/slice build/scan.so
	objcopy -O binary -j .text build/walk.o build/proved.bin
	objcopy -O binary -j .ht_code $< build/code.bin
	objcopy -O binary -j .ht_table $< build/data.bin
	cmp build/proved.bin build/code.bin
	cmp build/table.bin build/data.bin
	objcopy -O binary -j .text build/scan.o build/rawscan.bin
	objcopy -O binary -j .text build/scan.so build/libscan.bin
	objcopy -O binary -j .ht_digits build/scan.so build/libdigits.bin
	cmp build/rawscan.bin build/libscan.bin
	cmp build/digits.bin build/libdigits.bin
	sha256sum build/{slice,walk.o,code.bin,table.bin,scan.so,rawscan.bin,digits.bin}
build/scan-test: tests/scan.c build/scan.o src/digits.S build/digits.bin
	$(CC) $(CFLAGS) -o $@ tests/scan.c build/scan.o src/digits.S
test: check build/scan-test
	build/scan-test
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
	rm -f build/{slice,*.bin,walk.o,code.o,scan.o,scan.so}

.PHONY: scan-benchmark scan-traces
scan-traces: check
	python3 tests/scan_traces.py build/{prime,hol_lib,first-pruned,multi}.50
scan-benchmark: check
	SCAN_SAMPLE=build/first.digits python3 tests/scan_traces.py build/first-pruned.50
	python3 benchmark/scan.py build/first.digits >build/scan.json
