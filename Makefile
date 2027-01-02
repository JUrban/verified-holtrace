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
check: build/typed build/bijtheorem.so build/bijpublish.so build/fact.bin build/bijselect.so build/dread.so build/bijclaim.so build/bijlaw.so build/bijcore.so build/bijapp.so build/bijuse.so build/atypes.so build/acheck.so build/anames.so build/apins.so build/opfresh.so build/opindex.so build/ajoin.so build/aparam.so build/avector.so build/tvargs.so build/tvfind.so build/ordered.so build/acover.so build/mention.so build/aintro.so build/aread.so build/descriptor.so build/bfull.so build/tyextend.so build/tyresolve.so build/tyread.so build/tyarity.so build/tylookup.so build/typaram.so build/tybuild.so build/ahead.so build/witness.so build/excluded-middle build/pair-exists build/basis build/mono build/prex build/exists-unique build/opaque-test build/defhead.so build/manifest.so build/seal.so build/scheme.so build/qvar-test build/qualify.so build/specified build/exports build/ten build/tclaim-test build/tmatch-test build/nine build/srule-test build/eight-large build/sclaim-test build/sbind-test build/smatch-test build/eight build/rawfree.bin build/visit-test build/seven build/inference build/sets-test build/unique-test build/weave-test build/cached build/alpha.so build/rawalpha.bin build/project.so build/rawproject.bin build/unary build/merge-test build/rawmerge.bin build/slice build/claims-test build/sequence.so build/fixed-test build/slot.so build/duo.so build/finish.o build/scan.so build/index.so build/arena.so build/fetch.so build/find.so build/intern.so build/fast.so build/bind.so build/node.so build/app.so build/apply.so build/pair.so build/args.so build/comb.so build/abs.so build/emit.so build/extendcomb.so build/extendabs.so build/name.so build/publish.so build/tyvar.so build/token.so build/fun.so build/tycon.so build/constructor.so build/atom.so build/variable.so build/unfun.so build/predicate.so build/primitive.so build/constant.so build/line.so build/header.so build/record.so build/drive-test build/declarations-test
	objcopy -O binary -j .text build/alpha.so build/libalpha.bin
	cmp build/rawalpha.bin build/libalpha.bin
	objcopy -O binary -j .text build/project.so build/libproject.bin
	cmp build/rawproject.bin build/libproject.bin
	objcopy -O binary -j .ht_merge build/merge-test build/libmerge.bin
	cmp build/rawmerge.bin build/libmerge.bin
	objcopy -O binary -j .text build/walk.o build/proved.bin
	objcopy -O binary -j .ht_code build/slice build/code.bin
	objcopy -O binary -j .ht_table build/slice build/data.bin
	cmp build/proved.bin build/code.bin
	cmp build/table.bin build/data.bin
	objcopy -O binary -j .text build/scan.o build/rawscan.bin
	objcopy -O binary -j .text build/scan.so build/libscan.bin
	objcopy -O binary -j .ht_digits build/scan.so build/libdigits.bin
	cmp build/rawscan.bin build/libscan.bin
	cmp build/digits.bin build/libdigits.bin
	objcopy -O binary -j .text build/index.o build/rawindex.bin
	objcopy -O binary -j .text build/index.so build/libindex.bin
	objcopy -O binary -j .ht_classes build/index.so build/libclasses.bin
	cmp build/rawindex.bin build/libindex.bin
	cat build/digits.bin build/short.bin | cmp - build/libclasses.bin
	for f in put get; do \
	  objcopy -O binary -j .text build/$$f.o build/$$f.bin && \
	  objcopy -O binary -j .ht_$$f build/arena.so build/lib$$f.bin && \
	  cmp build/$$f.bin build/lib$$f.bin || exit 1; done
	objcopy -O binary -j .text build/fetch.o build/rawfetch.bin
	objcopy -O binary -j .text build/fetch.so build/libfetch.bin
	objcopy -O binary -j .ht_classes build/fetch.so build/fetchclasses.bin
	cmp build/rawfetch.bin build/libfetch.bin
	cat build/digits.bin build/short.bin | cmp - build/fetchclasses.bin
	objcopy -O binary -j .text build/find.o build/rawfind.bin
	objcopy -O binary -j .text build/find.so build/libfind.bin
	cmp build/rawfind.bin build/libfind.bin
	objcopy -O binary -j .text build/intern.o build/rawintern.bin
	objcopy -O binary -j .text build/intern.so build/libintern.bin
	cmp build/rawintern.bin build/libintern.bin
	objcopy -O binary -j .text build/fast.o build/rawfast.bin
	objcopy -O binary -j .text build/fast.so build/libfast.bin
	cmp build/rawfast.bin build/libfast.bin
	for f in sequence slot duo record header line constant primitive predicate unfun variable atom constructor tycon fun token tyvar publish name bind node app apply pair args comb abs emit extendcomb extendabs; do \
	  objcopy -O binary -j .text build/$$f.o build/raw$$f.bin && \
	  objcopy -O binary -j .text build/$$f.so build/lib$$f.bin && \
	  cmp build/raw$$f.bin build/lib$$f.bin || exit 1; done
	for f in sequence slot duo constant variable constructor tycon fun pair args comb abs extendcomb extendabs; do \
	  objcopy -O binary -j .ht_classes build/$$f.so build/$${f}classes.bin && \
	  cmp build/$${f}classes.bin <(cat build/digits.bin build/short.bin) && \
	  sha256sum build/$$f.so build/raw$$f.bin build/$${f}classes.bin || exit 1; \
	done
	objcopy -O binary -j .ht_drive build/drive-test build/libdrive.bin
	head -c $$(wc -c < build/rawdrive.bin) build/libdrive.bin | cmp - build/rawdrive.bin
	objcopy -O binary -j .ht_declarations build/declarations-test build/libdispatch.bin
	cat build/rawdrive.bin build/dispatch.bin >build/declprefix.bin
	head -c $$(wc -c < build/declprefix.bin) build/libdispatch.bin | cmp - build/declprefix.bin
	objcopy -O binary -j .ht_fixed build/fixed-test build/libfixed.bin
	cat build/declprefix.bin build/rawfixed.bin >build/fixedprefix.bin
	head -c $$(wc -c < build/fixedprefix.bin) build/libfixed.bin | cmp - build/fixedprefix.bin
	cat build/fixedprefix.bin build/rawsub.bin >build/queueprefix.bin
	head -c $$(wc -c < build/queueprefix.bin) build/libfixed.bin | cmp - build/queueprefix.bin
	objcopy -O binary -j .ht_claims build/claims-test build/libclaims.bin
	cat build/fixedprefix.bin build/rawclaims.bin >build/claimprefix.bin
	head -c $$(wc -c < build/claimprefix.bin) build/libclaims.bin | cmp - build/claimprefix.bin
	objcopy -O binary -j .ht_target build/claims-test build/libtarget.bin
	cat build/claimprefix.bin build/rawtarget.bin >build/targetprefix.bin
	head -c $$(wc -c < build/targetprefix.bin) build/libtarget.bin | cmp - build/targetprefix.bin
	sha256sum build/targetprefix.bin
	objcopy -O binary -j .ht_assume build/claims-test build/libassume.bin
	cat build/targetprefix.bin build/rawassume.bin >build/assumeprefix.bin
	head -c $$(wc -c < build/assumeprefix.bin) build/libassume.bin | cmp - build/assumeprefix.bin
	sha256sum build/assumeprefix.bin
	objcopy -O binary -j .ht_rb build/claims-test build/librb.bin
	objcopy -O binary -j .ht_unary build/claims-test build/libunary.bin
	cat build/assumeprefix.bin build/rawrb.bin >build/rbprefix.bin
	head -c $$(wc -c < build/rbprefix.bin) build/librb.bin | cmp - build/rbprefix.bin
	cat build/rbprefix.bin build/rawdeny.bin | cmp - build/libunary.bin
	objcopy -O binary -j .ht_unary build/unary build/unary.bin
	objcopy -O binary -j .ht_classes build/unary build/unaryclasses.bin
	cmp build/unary.bin build/libunary.bin
	cat build/digits.bin build/short.bin | cmp - build/unaryclasses.bin
	sha256sum build/unary.bin
	sha256sum build/claimprefix.bin build/queueprefix.bin
	sha256sum build/fixedprefix.bin build/declprefix.bin build/rawdrive.bin
	sha256sum build/{record.so,rawrecord.bin}
	sha256sum build/{header.so,rawheader.bin}
	sha256sum build/{line.so,rawline.bin}
	sha256sum build/{primitive.so,rawprimitive.bin}
	sha256sum build/{predicate.so,rawpredicate.bin}
	sha256sum build/{unfun.so,rawunfun.bin}
	sha256sum build/{atom.so,rawatom.bin}
	sha256sum build/{token.so,rawtoken.bin}
	sha256sum build/{tyvar.so,rawtyvar.bin}
	sha256sum build/{publish.so,rawpublish.bin}
	sha256sum build/{name.so,rawname.bin}
	sha256sum build/{emit.so,rawemit.bin}
	sha256sum build/{apply.so,rawapply.bin,app.so,rawapp.bin,node.so,rawnode.bin,bind.so,rawbind.bin}
	sha256sum build/{fast.so,rawfast.bin}
	sha256sum build/{intern.so,rawintern.bin,insertcode.bin}
	sha256sum build/{find.so,rawfind.bin}
	sha256sum build/{fetch.so,rawfetch.bin,fetchclasses.bin}
	sha256sum build/{arena.so,get.bin,put.bin}
	sha256sum build/{index.so,rawindex.bin,libclasses.bin}
	sha256sum build/{slice,walk.o,code.bin,table.bin,scan.so,rawscan.bin,digits.bin}
build/scan-test: tests/scan.c build/scan.o src/digits.S build/digits.bin
	$(CC) $(CFLAGS) -o $@ tests/scan.c build/scan.o src/digits.S
test: check test-imports test-filter test-compact build/weave-test build/merge-test build/scan-test build/index-test build/arena-test build/find-test build/intern-test build/fast-test build/node-test build/app-test build/apply-test build/publish-test build/tyvar-test build/token-test build/constructor-test build/variable-test build/primitive-test build/declarations-test build/line-test
	build/merge-test
	build/weave-test
	build/unique-test
	build/sets-test
	build/visit-test
	build/smatch-test
	build/tmatch-test
	build/tclaim-test
	build/sbind-test
	build/sclaim-test
	build/srule-test
	build/drive-test
	build/fixed-test
	build/claims-test
	build/line-test
	build/declarations-test
	build/primitive-test
	build/variable-test
	build/constructor-test
	build/token-test
	build/tyvar-test
	build/publish-test
	python3 tests/name.py
	build/qvar-test
	python3 tests/scheme.py
	python3 tests/witness.py
	python3 tests/parameters.py
	python3 tests/tybuild.py
	python3 tests/typaram.py
	python3 tests/tyresolve.py
	python3 tests/descriptor.py
	python3 tests/tylookup.py
	python3 tests/opindex.py
	python3 tests/apins.py
	python3 tests/anames.py
	python3 tests/seal.py
	python3 tests/manifest.py
	python3 tests/defhead.py
	python3 tests/bijections.py
	python3 tests/typed.py
	python3 tests/opaque.py
	build/apply-test
	build/app-test
	build/node-test
	build/fast-test
	build/intern-test
	build/find-test
	build/arena-test
	build/index-test
	build/scan-test
	python3 tests/unary.py
	python3 tests/cached.py
	python3 tests/inference.py
	python3 tests/seven.py
	python3 tests/eight.py
	python3 tests/large.py
	python3 tests/nine.py
	python3 tests/ten.py
	python3 tests/exports.py
	python3 tests/specified.py
	python3 tests/project.py
	python3 tests/segments.py
	python3 tests/candle_export.py
	python3 tests/test.py
.PHONY: prove-exports prove-specified prove-outer
prove-outer: check audit
	scripts/prove.sh outer
prove-specified: check audit
	scripts/prove.sh specified
prove-exports: check audit
	scripts/prove.sh exports
machine: check
	scripts/prove.sh machine
semantic:
	scripts/prove.sh semantic
.PHONY: requests test-requests
requests: build/requests
build/requests.o: src/requests.S | build
	$(CC) -c $< -o $@
build/requests-diagnostic.o: src/requests.S | build
	$(CC) -DRQ_DIAGNOSTIC -c $< -o $@
build/requests: src/request_launch.c src/request_io.h src/requests.inc build/requests.o build/requests-diagnostic.o | build
	$(CC) $(CFLAGS) $< build/requests.o build/requests-diagnostic.o -o $@
test-requests: requests
	python3 scripts/check-requests-image.py
	python3 tests/requests.py

.PHONY: prove-goals prove-requests prove-request-theorems prove-request-program prove-requests-machine
prove-requests-machine: audit build/requests.o
	scripts/prove.sh requests-machine
prove-request-program: audit
	scripts/prove.sh request-program
.PHONY: prove-fast-rules
prove-fast-rules: audit
	scripts/prove.sh fast-rules

# Transitional binary-format test harness. Only the assembly routines
# listed in the proof target are covered, never the surrounding C.
build/bin_apply.o: fast/apply.S | build
	$(CC) -c -o $@ $<
build/bin_guard.o: fast/guard.S | build
	$(CC) -c -o $@ $<
build/bin_comb.o: build/bin_guard.o build/bin_apply.o
	objcopy --set-section-alignment .text=1 build/bin_apply.o build/bin_tail.o
	ld -r build/bin_guard.o build/bin_tail.o -o $@
build/bin_seek.o: fast/seek.S | build
	$(CC) -c -o $@ $<
build/bin_%.bin: build/bin_%.o
	objcopy -j .text -O binary $< $@
build/bin_abs.o: fast/abstract.S build/bin_guard.bin build/bin_seek.bin
	$(CC) -c -o $@ $<
build/bin_alpha.o: fast/alpha.S | build
	$(CC) -c -o $@ $<
build/bin_begin.o: fast/begin.S | build
	$(CC) -c -o $@ $<
build/bin_pair.o: fast/pair.S | build
	$(CC) -c -o $@ $<
build/bin_publish.o: fast/publish.S | build
	$(CC) -c -o $@ $<
build/bin_decompose.o: fast/decompose.S | build
	$(CC) -c -o $@ $<
build/bin_basic.o: fast/basic.S build/bin_publish.bin build/bin_decompose.bin
	$(CC) -c -o $@ $<
build/bin_pack.o: fast/pack.S | build
	$(CC) -c -o $@ $<
build/bin_finish.o: fast/finish.S build/bin_pack.bin
	$(CC) -c -o $@ $<
build/bin_collect.o: fast/collect.S | build
	$(CC) -c -o $@ $<
build/bin_match.o: fast/match.S | build
	$(CC) -c -o $@ $<
build/bin_capture.o: fast/capture.S build/bin_seek.bin
	$(CC) -c -o $@ $<
build/bin_build.o: fast/build.S | build
	$(CC) -c -o $@ $<
build/bin_exclude.o: fast/exclude.S build/bin_seek.bin
	$(CC) -c -o $@ $<
build/bin_leaf.o: fast/leaf.S build/bin_exclude.bin build/bin_match.bin build/bin_alpha.bin
	$(CC) -c -o $@ $<
build/bin_general.o: fast/alpha.S build/bin_leaf.bin
	$(CC) -DHT_GENERAL -c -o $@ $<
build/bin_walk.o: fast/walk.S build/bin_match.bin build/bin_general.bin
	$(CC) -c -o $@ $<
build/bin_instance.o: fast/instance.S build/bin_build.bin build/bin_walk.bin
	$(CC) -c -o $@ $<
build/fast-hybrid: fast/chk.c build/bin_finish.o build/bin_collect.o build/bin_basic.o build/bin_decompose.o build/bin_publish.o build/bin_begin.o build/bin_pair.o fast/build.h build/bin_instance.o fast/goal.h fast/kdefs.h fast/kern.h fast/match.h build/bin_comb.o build/bin_seek.o build/bin_abs.o build/bin_alpha.o build/bin_walk.o build/bin_capture.o build/bin_general.o
	$(CC) -O3 -march=native -DHT_NATIVE_APPLY -DHT_NATIVE_SEEK -DHT_NATIVE_ABS -DHT_NATIVE_ALPHA -DHT_NATIVE_MATCH -DHT_NATIVE_BUILD -DHT_NATIVE_GENERAL -DHT_NATIVE_INSTANCE -DHT_NATIVE_PAIRS -DHT_NATIVE_PUBLISH -DHT_NATIVE_DECOMPOSE -DHT_NATIVE_BASIC -DHT_NATIVE_COLLECT -DHT_NATIVE_FINISH -o $@ $< $(filter %.o,$^)
.PHONY: test-fast-hybrid prove-fast-x86
build/test-bin-comb: fast/test-comb.c build/bin_comb.o
	$(CC) $(CFLAGS) -o $@ $^
build/test-bin-seek: fast/test-seek.c build/bin_seek.o
	$(CC) $(CFLAGS) -o $@ $^
build/test-bin-abs: fast/test-abs.c build/bin_abs.o
	$(CC) $(CFLAGS) -o $@ $^
build/test-bin-alpha: fast/test-alpha.c build/bin_alpha.o
	$(CC) $(CFLAGS) -o $@ $^
build/test-bin-match: fast/test-match.c fast/match.h build/bin_match.o build/bin_capture.o
	$(CC) $(CFLAGS) -o $@ $< build/bin_match.o build/bin_capture.o
build/test-bin-build: fast/test-build.c fast/build.h fast/match.h build/bin_build.o build/bin_capture.o build/bin_match.o build/bin_walk.o build/bin_instance.o
	$(CC) $(CFLAGS) -o $@ $< $(filter %.o,$^)
build/test-bin-general: fast/test-general.c fast/match.h build/bin_general.o
	$(CC) $(CFLAGS) -o $@ $< build/bin_general.o
build/test-bin-pairs: fast/test-pairs.c fast/match.h build/bin_begin.o build/bin_pair.o
	$(CC) $(CFLAGS) -o $@ $< $(filter %.o,$^)

build/test-bin-publish: fast/test-publish.c build/bin_publish.o
	$(CC) $(CFLAGS) -o $@ $^
build/test-bin-decompose: fast/test-decompose.c build/bin_decompose.o
	$(CC) $(CFLAGS) -o $@ $^
build/test-bin-basic: fast/test-basic.c build/bin_basic.o
	$(CC) $(CFLAGS) -o $@ $^
build/test-bin-collect: fast/test-collect.c build/bin_collect.o
	$(CC) $(CFLAGS) -o $@ $^
build/test-bin-finish: fast/test-finish.c build/bin_finish.o
	$(CC) $(CFLAGS) -o $@ $^
test-fast-hybrid: build/fast-hybrid build/test-bin-finish build/test-bin-comb build/test-bin-seek build/test-bin-abs build/test-bin-alpha build/test-bin-match build/test-bin-build build/test-bin-general build/test-bin-pairs build/test-bin-publish build/test-bin-decompose build/test-bin-basic build/test-bin-collect
	build/test-bin-comb
	build/test-bin-seek
	build/test-bin-abs
	build/test-bin-alpha
	build/test-bin-match
	build/test-bin-build
	build/test-bin-general
	build/test-bin-pairs
	build/test-bin-publish
	build/test-bin-decompose
	build/test-bin-basic
	build/test-bin-collect
	build/test-bin-finish
	python3 fast/attack.py $<
prove-fast-x86: audit build/bin_finish.o build/bin_collect.o build/bin_basic.o build/bin_decompose.o build/bin_publish.o build/bin_begin.o build/bin_pair.o build/bin_comb.o build/bin_seek.o build/bin_abs.o build/bin_alpha.o build/bin_match.o build/bin_capture.o build/bin_build.o build/bin_general.o build/bin_walk.o build/bin_instance.o
	scripts/prove.sh fast-x86
prove-goals:
	scripts/prove.sh goals
prove-requests: audit
	scripts/prove.sh requests
prove-request-theorems: audit
	scripts/prove.sh request-theorems
audit:
	python3 scripts/check-audit.py
	! grep -En '\b(new_axiom|mk_thm|CHEAT_TAC|admit|sorry|Obj\.magic)\b' proof/*.ml
prove: audit semantic machine prove-exports prove-specified prove-outer
build/measure: benchmark/measure.c | build
	$(CC) $(CFLAGS) -o $@ $<
benchmark: check build/measure
	CPU=$${CPU:-18} python3 benchmark/run.py build/holtrace-20261122/holtrace-verify build/{prime,hol_lib,multi}.50 >build/reference.json
	python3 benchmark/shared.py
profile:
	benchmark/profile.sh >build/profile.txt
fermat:
	taskset -c 1-16 scripts/fermat.sh
.PHONY: core core-fermat
core:
	python3 scripts/core.py
core-fermat:
	python3 scripts/core.py --fermat
replay: core
	scripts/replay.sh
clean:
	rm -f build/holtrace-statements build/holtrace-statements-[0-9]*
	rm -f build/{requests,requests.o,requests-diagnostic.o,requests-stream,requests-large,requests-many,echo-launch.o,fermat.hints}
	rm -f build/{scale-launch.o,scale-memory.o,scale-call.o,scale_relay.o,scale_relay.bin}
	rm -f build/{requests-arena,reserve-launch.o,reserve-call.o,reserve.o,reserve.bin}
	rm -f build/{holtrace-goals,holtrace-goals-legacy,holtrace-goals-intro,test-sheet-scan,deck.o,sheet*.o,goals-launch.o,goals-call.o,reserve-test}
	rm -f build/diagnose-goals build/diagnose-goals-small build/holtrace-goals-retry build/holtrace-goals-{small,large} build/intro-large.{image,bin} build/holtrace-task-large{,.image,.bin}
	rm -f build/{check-deep,check-long,checker-long,checker-large,check-large}{,.image,.bin}
	rm -f build/{checker-deep{,.image,.bin},check-framer-deep{,.image,.bin},check-framer.bin,deep-framer.tokens,framer.sexp,depth,deep-include/framer-goal.h}
	rm -f build/{archive,archive.image,shorten,sequents,redirect,blocks,shortening-fermat.json}
	rm -f build/{framer.tokens,framer-goal.h,check-framer,check-framer.image,proof-counts.json}
	rm -f build/paired-checker-{snapshot,base,prime,multi}.json
	rm -f build/typed-combined{,.bin,.classes} build/typed-combined-{base,start}{,.image,.bin} build/verified-holtrace{,.bin,.image}
	rm -f build/paired-quartet-{base,snapshot}.json build/typed-quartet{,.bin,.classes} build/typed-quartet-{base,start}{,.image,.bin}
	rm -f build/marker-{0,15,19,31}{,.image} build/marker.json build/marker-long.json build/anchor-512.50
	rm -f build/octets-{4,8}{,.bin,.image,.o,-test} build/octets.json
	rm -f build/typed-marker-profile*.json build/paired-marker-{base,snapshot}.json build/typed-marker{,.bin,.classes} build/typed-marker-{base,start}{,.bin,.image}
	rm -f build/typed-refs-profile*.json build/paired-refs-{base,snapshot}.json build/typed-refs{,.classes,.bin} build/typed-refs-{start,base}{,.bin,.image}
	rm -f build/paired-late-{base,snapshot}.json build/typed-late{,.classes,.bin} build/typed-late-{start,base}{,.bin,.image}
	rm -f build/late.{o,bin} build/bucket-{20,22,25,28}-{4,6,7,8,10,12,15}{,.image} build/bucket-{atom,offset,narrow}.json
	rm -f build/typed-scan-{base,start}{,.image,.bin} build/{hint-scan-test,hint-scan.json,paired-scan-{base,snapshot}.json,scan-{base,start}{,.image}}
	rm -f build/typed-adapt{,.bin,.image} build/paired-adapt-{prime,multi}.json
	rm -f build/typed-library{,.bin,.image} build/paired-library-{prime,multi}.json
	rm -f build/typed-{near,mask}{,.bin,.classes,-start,-start.image,-start.bin} build/paired-{near-snapshot,mask-snapshot,base,snapshot,mask}.json
	rm -f build/typed-frame{,.classes,.bin} build/typed-frame-{start,base}{,.bin,.image}
	rm -f build/late-prefix.json build/shortcut-{1,2,3,4,5}{,.o,.bin,.image,.core,.mk,.S} build/shortcut-prefix.json
	rm -f build/frame-{byte,quad}{,-test,.S,.mk,.o,.bin,.core,.image} build/frame-{prefix,full}.json
	rm -f build/typed-near-profile*.json build/typed-near-base{,.bin,.image} build/paired-near-base.json build/{mask-control,mask-direct}{,.bin} build/{near.o,near.bin,near-test,mask_close.o,mask_close.bin,mask_project.o,mask_project.bin,all-hints.json,typed-start-base,typed-start-base.image}
	rm -f build/{origin-{control,direct}{,.bin},paired-origin.json,paired-hints.json,startup.o,startup.bin,typed-start,typed-start.bin,typed-start.image,reuse,reuse.c,reuse.S,reuse-bind.bin,counters,thp-triples.json,typed-wide-thp,typed-wide-thp.bin,typed-wide-thp.classes,typed-compact-thp,typed-compact-thp.bin,typed-compact-thp.classes,compact-test,live,live-pruned.json,live-joined.json,typed-joined.json,typed-compact,typed-compact.bin,typed-compact.classes,typed-multi,typed-multi.bin,multi-goal.h,filter.o,filter.bin,filter-test,try-filter,try-filter.bin,try-filter.classes,try-launch.c,try-wrapper.S,typed-filter,typed-filter.bin,typed-filter.classes,typed-wide,typed-wide.bin,typed-wide.classes,typed-case,typed-profile,typed-profile.bin,typed-parts.txt,typed,typed.classes,typed.bin,typed-goals.h,anchor.bin,anchor.o,anchors.h,typeddrive.o,rawtypeddrive.bin,typedgate.o,typedgate.bin,bijtheorem.o,bijtheorem.bin,bijtheorem.so,bijpublish.o,bijpublish.bin,bijpublish.so,fact.o,fact.bin,bijselect.o,bijselect.bin,bijselect.so,dread.o,dread.bin,dread.so,bijclaim.o,bijclaim.bin,bijclaim.so,bijlaw.o,bijlaw.bin,bijlaw.so,bijcore.o,bijcore.bin,bijcore.so,bijapp.o,bijapp.bin,bijapp.so,bijuse.o,bijuse.bin,bijuse.so,bijlookup.o,bijlookup.bin,ainstall.o,ainstall.bin,ainsert.o,ainsert.bin,atypes.o,atypes.bin,atypes.so,ascheme.o,ascheme.bin,tyfun.o,tyfun.bin,tystamp.o,tystamp.bin,acheck.o,acheck.bin,acheck.so,anames.o,anames.bin,anames.so,apins.o,apins.bin,apins.so,opfresh.o,opfresh.bin,opfresh.so,opindex.o,opindex.bin,opindex.so,ajoin.o,ajoin.bin,ajoin.so,aparam.o,aparam.bin,aparam.so,apcheck.o,apcheck.bin,avector.o,avector.bin,avector.so,tvargs.o,tvargs.bin,tvargs.so,tvfind.o,tvfind.bin,tvfind.so,ordered.o,ordered.bin,ordered.so,acover.o,acover.bin,acover.so,mention.o,mention.bin,mention.so,apred.o,apred.bin,aintro.o,aintro.bin,aintro.so,rahead.bin,aread.o,aread.bin,aread.so,dfield.o,dfield.bin,descriptor.o,descriptor.bin,descriptor.so,bfull.o,bfull.bin,bfull.so,tycommit.o,tycommit.bin,tyextend.o,tyextend.bin,tyextend.so,tyresolve.o,tyresolve.so,tyresolve.bin,tyread.o,tyread.so,tyread.bin,tyarity.o,tyarity.so,tyarity.bin,tylookup.o,tylookup.so,tylookup.bin,typaram.o,typaram.so,typaram.bin,tybuild.o,tychain.o,tybuild.bin,tychain.bin,tybuild.so,ahead.o,ahead.so,rawtrio.bin,rawwitness.bin,trio.o,witness.o,witness.so,excluded-middle,excluded-middle.h,excluded-middle.classes,pair-exists,pair-exists.h,pair-exists.classes,classical.h,basis,basis.h,basis.classes,flex.o,exists-unique,exists-unique.h,exists-unique.classes,exists-unique-{12,14,19,24}{,.bin,.classes},prex,prex.h,prex.classes,prex-{12,14,19}{,.bin,.classes},mono,mono-{12,14,19}{,.bin,.classes},mono.bin,mono.classes,mono.h,opaque-test,opaque-test.bin,opaquedrive.o,rawopaquedrive.bin,opaquegate.o,rawopaquegate.bin,defhead.so,defhead.o,rawdefhead.bin,manifest.so,manifest.o,rawmanifest.bin,seal.so,seal.o,rawseal.bin,scheme.so,scheme.o,rawscheme.bin,qvar-test,qvar.o,payloadq.bin,wrapq.o,wrapq.bin,qualify.so,qualify.o,qualifycode.bin,specified,specified.o,specified.classes,expect.o,exports,exports.classes,exportdrive.o,exportgate.o,slash.o,ten,ten.classes,topen.o,tranges.o,tbind.o,tclaim-test,tmatch.o,tmatch-test,nine,nine.bin,nine.classes,bodyinst.bin,guardinst.o,rawguardinst.bin,sopen.o,sranges.o,rawsopen.bin,rawsranges.bin,rawsrule.bin,srule-test,test-srule.bin,eight-large,eight-large.bin,eight-large.classes,sclaim-test,scompare.o,scover.o,sclaim.o,rawscompare.bin,rawscover.bin,rawsclaim.bin,project-sclaim,sbind-test,sbind.o,rawsbind.bin,smatch-test,smatch.o,rawsmatch.bin,project-smatch,project-inst,eight,absload.o,absmatch.o,setone.o,seven,absopen.o,visit-test,project-visit,visit.o,trans.o,holdleft.o,holdclaim.o,mkcomb.o,inference,triple.o,twice.o,guard*.o,orient.o,setpair.o,setopen.o,sets-test,unique.o,unique-test,weave-test,weave.o,cached,precache.o,refl.o,alpha.so,alpha.o,project.so,project.o,close.o,lintern.o,unary,deny.o,rb.o,equation.o,assume.o,merge.o,merge-test,target.o,goal.o,claims.o,claims-test,sub.o,sequence.o,sequence.so,series.o,fixed.o,fixed-test,slot.o,slot.so,duo.o,duo.so,wrap?.o,dispatch.o,drive.o,drive-test,slice,*.bin,walk.o,code.o,scan.o,scan.so,index.o,index.so,record.so,record.o,header.so,header.o,line-test,line.so,line.o,declarations-test,constant.so,constant.o,primitive.so,primitive.o,primitive-test,predicate.so,predicate.o,unfun.so,unfun.o,variable-test,variable.so,variable.o,atom.so,atom.o,constructor-test,constructor.so,constructor.o,tycon.so,tycon.o,fun.so,fun.o,token.o,token.so,token-test,tyvar-test,tyvar.o,tyvar.so,publish-test,publish.o,publish.so,name.o,name.so,extendcomb.o,extendcomb.so,extendabs.o,extendabs.so,finish.o,emit.o,emit.so,abs.o,abs.so,comb-bench,payloads,comb.o,comb.so,args.o,args.so,pair.o,pair.so,apply-test,apply.o,apply.so,app-test,app.o,app.so,node.o,node.so,bind.o,bind.so,node-test,fast.o,fast.so,fast-test,insert.o,intern.o,intern.so,intern-test,find.o,find.so,find-test,fetch.o,fetch.so,put.o,get.o,linked-*.o,arena.so,arena-test,index-test,scan-test}

.PHONY: scan-benchmark scan-traces
scan-traces: check
	python3 tests/scan_traces.py build/{prime,hol_lib,first-pruned,multi}.50
scan-benchmark: check
	SCAN_SAMPLE=build/first.digits python3 tests/scan_traces.py build/first-pruned.50
	python3 benchmark/scan.py build/first.digits >build/scan.json

build/short.bin: src/short.py | build
	python3 $< $@
build/scancore.bin: build/scan.o
	objcopy -O binary -j .text $< build/scantmp.bin
	test "$$(tail -c 1 build/scantmp.bin | od -An -tx1 | tr -d ' ')" = c3
	head -c -1 build/scantmp.bin >$@
build/index.o: src/index.S build/scancore.bin
	$(CC) -c -o $@ $<
build/index.so: build/index.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ build/index.o src/classes.S
build/index-test: tests/index.c tests/pair.S build/trio.o build/index.o build/sequence.so build/slot.so build/duo.so build/fetch.so build/pair.so build/args.so build/fun.so build/tycon.so
	$(CC) $(CFLAGS) -o $@ tests/index.c tests/pair.S build/trio.o build/index.o -Lbuild -l:sequence.so -l:slot.so -l:duo.so -l:fetch.so -l:pair.so -l:args.so -l:fun.so -l:tycon.so -Wl,-rpath,'$$ORIGIN'

.PHONY: index-traces
index-traces: build/index.so
	CHECK_INDEX=1 python3 tests/scan_traces.py build/{prime,hol_lib,first-pruned,multi}.50

build/put.o build/get.o: build/%.o: src/%.S | build
	$(CC) -c -o $@ $<
build/linked-%.o: build/%.o
	objcopy --rename-section .text=.ht_$*,alloc,load,readonly,code,contents $< $@
build/arena.so: build/linked-get.o build/linked-put.o
	$(CC) -shared -nostdlib -o $@ $^
build/arena-test: tests/arena.c build/arena.so
	$(CC) $(CFLAGS) -o $@ $< -Lbuild -l:arena.so -Wl,-rpath,'$$ORIGIN'

build/indexcode.bin: build/index.o
	objcopy -O binary -j .text $< $@
build/slot.o: src/slot.S build/indexcode.bin
	$(CC) -c -o $@ $<
build/slotcode.bin: build/slot.o
	objcopy -O binary -j .text $< $@
build/duo.o: src/duo.S build/slotcode.bin
	$(CC) -c -o $@ $<
build/slot.so: build/slot.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S
build/duo.so: build/duo.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S
build/fetch.o: src/fetch.S build/indexcode.bin
	$(CC) -c -o $@ $<
build/fetch.so: build/fetch.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ build/fetch.o src/classes.S

.PHONY: fetch-traces
fetch-traces: check
	CHECK_FETCH=1 python3 tests/scan_traces.py build/{prime,hol_lib,first-pruned,multi}.50

build/find.o: src/find.S | build
	$(CC) -c -o $@ $<
build/find.so: build/find.o
	$(CC) -shared -nostdlib -o $@ $<
build/find-test: tests/find.c build/find.so
	$(CC) $(CFLAGS) -o $@ $< -Lbuild -l:find.so -Wl,-rpath,'$$ORIGIN'

build/insert.o: src/insert.S | build
	$(CC) -c -o $@ $<
build/insertcode.bin build/findcode.bin: build/%code.bin: build/%.o
	objcopy -O binary -j .text $< $@
build/intern.o: src/intern.S build/findcode.bin build/insertcode.bin
	$(CC) -c -o $@ $<
build/intern.so: build/intern.o
	$(CC) -shared -nostdlib -o $@ $<
build/intern-test: tests/intern.c build/intern.so
	$(CC) $(CFLAGS) -o $@ $< -Lbuild -l:intern.so -Wl,-rpath,'$$ORIGIN'

build/fast.o: src/fast.S | build
	$(CC) -c -o $@ $<
build/fast.so: build/fast.o
	$(CC) -shared -nostdlib -o $@ $<
build/fast-test: tests/intern.c build/fast.so
	$(CC) $(CFLAGS) -Dht_intern64=ht_intern_fast -o $@ $< -Lbuild -l:fast.so -Wl,-rpath,'$$ORIGIN'

.PHONY: intern-benchmark
intern-benchmark: check
	python3 benchmark/keys.py build/first-pruned.50 build/app.keys
	python3 benchmark/intern.py build/app.keys >build/intern.json

build/fastcode.bin: build/fast.o
	objcopy -O binary -j .text $< $@
build/bind.o: src/bind.S build/fastcode.bin
	$(CC) -c -o $@ $<
build/bind.so: build/bind.o
	$(CC) -shared -nostdlib -o $@ $<
build/bindcode.bin: build/bind.o
	objcopy -O binary -j .text $< $@
build/node.o: src/node.S build/bindcode.bin
	$(CC) -c -o $@ $<
build/node.so: build/node.o
	$(CC) -shared -nostdlib -o $@ $<
build/node-test: tests/node.c build/node.so build/bind.so
	$(CC) $(CFLAGS) -o $@ $< -Lbuild -l:node.so -l:bind.so -Wl,-rpath,'$$ORIGIN'

build/app.o: src/app.S | build
	$(CC) -c -o $@ $<
build/app.so: build/app.o
	$(CC) -shared -nostdlib -o $@ $<
build/app-test: tests/app.c build/app.so
	$(CC) $(CFLAGS) -o $@ $< -Lbuild -l:app.so -Wl,-rpath,'$$ORIGIN'

.PHONY: app-traces
app-traces: check
	python3 tests/app_traces.py tests/{pure,conj}.50 build/{prime,hol_lib,first-pruned,multi}.50

build/appcode.bin: build/app.o
	objcopy -O binary -j .text $< $@
build/apply.o: src/apply.S build/appcode.bin build/bindcode.bin
	$(CC) -c -o $@ $<
build/apply.so: build/apply.o
	$(CC) -shared -nostdlib -o $@ $<
build/apply-test: tests/apply.c build/apply.so build/node.so build/comb.so build/abs.so tests/emit.S build/emit.so build/extendcomb.so build/extendabs.so
	$(CC) $(CFLAGS) -o $@ $< tests/emit.S -Lbuild -l:emit.so -l:apply.so -l:node.so -l:comb.so -l:abs.so -l:extendcomb.so -l:extendabs.so -Wl,-rpath,'$$ORIGIN'

build/fetchcode.bin: build/fetch.o
	objcopy -O binary -j .text $< $@
build/pair.o: src/pair.S build/fetchcode.bin
	$(CC) -c -o $@ $<
build/pair.so: build/pair.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S

build/paircode.bin: build/pair.o
	objcopy -O binary -j .text $< $@
build/args.o: src/args.S build/paircode.bin
	$(CC) -c -o $@ $<
build/args.so: build/args.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S

build/argscode.bin build/applycode.bin: build/%code.bin: build/%.o
	objcopy -O binary -j .text $< $@
build/comb.o: src/comb.S build/argscode.bin build/applycode.bin
	$(CC) -c -o $@ $<
build/comb.so: build/comb.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S

.PHONY: comb-benchmark
build/comb-bench: benchmark/comb.c build/bind.o build/apply.o build/comb.o src/classes.S build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -o $@ benchmark/comb.c build/{bind,apply,comb}.o src/classes.S
comb-benchmark: check build/comb-bench build/payloads
	COMB_SAMPLE=build/comb.sample python3 tests/app_traces.py build/first-pruned.50
	taskset -c $${CPU:-18} build/payloads <build/comb.sample >build/payloads.txt
	python3 benchmark/comb.py build/comb.sample >build/comb.json
build/payloads: benchmark/payloads.c | build
	$(CC) $(CFLAGS) -o $@ $<

build/abs.o: src/abs.S build/argscode.bin build/bindcode.bin
	$(CC) -c -o $@ $<
build/abs.so: build/abs.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S

build/emit.o: src/emit.S | build
	$(CC) -c -o $@ $<
build/emit.so: build/emit.o
	$(CC) -shared -nostdlib -o $@ $<

build/emitcode.bin build/finishcode.bin build/combcode.bin build/abscode.bin: build/%code.bin: build/%.o
	objcopy -O binary -j .text $< $@
build/finish.o: src/finish.S build/emitcode.bin
	$(CC) -c -o $@ $<

build/extendcomb.o: src/extend.S build/finishcode.bin build/combcode.bin
	$(CC) -c -o $@ $<
build/extendabs.o: src/extend.S build/finishcode.bin build/abscode.bin
	$(CC) -DHT_ABS -c -o $@ $<
build/extendcomb.so build/extendabs.so: build/%.so: build/%.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S

build/name.o: src/name.S build/bindcode.bin
	$(CC) -c -o $@ $<
build/qualify.o: src/name.S build/bindcode.bin
	$(CC) -DHT_QUALIFY -c -o $@ $<
build/name.so: build/name.o
	$(CC) -shared -nostdlib -o $@ $<
build/qualify.so: tests/qualify.S build/qualifycode.bin
	$(CC) -shared -nostdlib -o $@ $<

build/publish.o: src/publish.S build/bindcode.bin
	$(CC) -c -o $@ $<
build/publish.so: build/publish.o
	$(CC) -shared -nostdlib -o $@ $<
build/publish-test: tests/publish.c build/publish.so build/atom.so
	$(CC) $(CFLAGS) -o $@ $< -Lbuild -l:publish.so -l:atom.so -Wl,-rpath,'$$ORIGIN'

build/qualifycode.bin build/namecode.bin build/publishcode.bin: build/%code.bin: build/%.o
	objcopy -O binary -j .text $< $@
build/tyvar.o: src/tyvar.S build/namecode.bin build/publishcode.bin
	$(CC) -c -o $@ $<
build/tyvar.so: build/tyvar.o
	$(CC) -shared -nostdlib -o $@ $<
build/tyvar-test: tests/tyvar.c tests/tyvar.S build/tyvar.so
	$(CC) $(CFLAGS) -o $@ $< tests/tyvar.S -Lbuild -l:tyvar.so -Wl,-rpath,'$$ORIGIN'

build/token.o: src/token.S | build
	$(CC) -c -o $@ $<
build/token.so: build/token.o
	$(CC) -shared -nostdlib -o $@ $<
build/token-test: tests/token.c build/token.so
	$(CC) $(CFLAGS) -o $@ $< -Lbuild -l:token.so -Wl,-rpath,'$$ORIGIN'

build/tokencode.bin: build/token.o
	objcopy -O binary -j .text $< $@
build/fun.o: src/fun.S build/tokencode.bin build/paircode.bin
	$(CC) -c -o $@ $<
build/fun.so: build/fun.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S

build/funcode.bin: build/fun.o
	objcopy -O binary -j .text $< $@
build/tycon.o: src/tycon.S build/funcode.bin
	$(CC) -c -o $@ $<
build/tycon.so: build/tycon.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S

build/tyconcode.bin: build/tycon.o
	objcopy -O binary -j .text $< $@
build/constructor.o: src/constructor.S build/tyconcode.bin build/publishcode.bin
	$(CC) -c -o $@ $<
build/constructor.so: build/constructor.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S
build/constructor-test: tests/constructor.c tests/tyvar.S build/tyvar.so build/constructor.so
	$(CC) $(CFLAGS) -o $@ $< tests/tyvar.S -Lbuild -l:tyvar.so -l:constructor.so -Wl,-rpath,'$$ORIGIN'

build/atom.o: src/atom.S build/emitcode.bin build/bindcode.bin
	$(CC) -c -o $@ $<
build/atom.so: build/atom.o
	$(CC) -shared -nostdlib -o $@ $<

build/atomcode.bin: build/atom.o
	objcopy -O binary -j .text $< $@
build/variable.o: src/variable.S build/fetchcode.bin build/namecode.bin build/atomcode.bin
	$(CC) -c -o $@ $<
build/qvar.o: src/variable.S build/fetchcode.bin build/qualifycode.bin build/atomcode.bin
	$(CC) -DHT_QUALIFY -c -o $@ $<
build/variable.so: build/variable.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S
build/variable-test: tests/variable.c tests/variable.S build/variable.so
	$(CC) $(CFLAGS) -o $@ $< tests/variable.S -Lbuild -l:variable.so -Wl,-rpath,'$$ORIGIN'

build/unfun.o: src/unfun.S | build
	$(CC) -c -o $@ $<
build/unfun.so: build/unfun.o
	$(CC) -shared -nostdlib -o $@ $<

build/unfuncode.bin: build/unfun.o
	objcopy -O binary -j .text $< $@
build/predicate.o: src/predicate.S build/unfuncode.bin
	$(CC) -c -o $@ $<
build/predicate.so: build/predicate.o
	$(CC) -shared -nostdlib -o $@ $<
build/primitive-test: tests/primitive.c tests/unfun.S build/unfun.so build/predicate.so build/primitive.so
	$(CC) $(CFLAGS) -o $@ $< tests/unfun.S -Lbuild -l:unfun.so -l:predicate.so -l:primitive.so -Wl,-rpath,'$$ORIGIN'

build/predicatecode.bin: build/predicate.o
	objcopy -O binary -j .text $< $@
build/primitive.o: src/primitive.S build/predicatecode.bin
	$(CC) -c -o $@ $<
build/primitive.so: build/primitive.o
	$(CC) -shared -nostdlib -o $@ $<

build/primitivecode.bin: build/primitive.o
	objcopy -O binary -j .text $< $@
build/constant.o: src/constant.S build/atomcode.bin build/fetchcode.bin build/primitivecode.bin
	$(CC) -c -o $@ $<
build/constant.so: build/constant.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S
build/declarations-test: tests/declarations.c src/layout.h tests/dispatch.S build/rawdrive.bin build/dispatch.bin tests/variable.S tests/tyvar.S build/tyvar.so build/constructor.so build/constant.so build/variable.so build/extendcomb.so build/extendabs.so
	$(CC) $(CFLAGS) -o $@ $< tests/dispatch.S tests/variable.S tests/tyvar.S -Lbuild \
	    -l:tyvar.so -l:constructor.so -l:constant.so -l:variable.so -l:extendcomb.so -l:extendabs.so -Wl,-rpath,'$$ORIGIN'

build/line.o: src/line.S | build
	$(CC) -c -o $@ $<
build/line.so: build/line.o
	$(CC) -shared -nostdlib -o $@ $<
build/line-test: tests/line.c tests/line.S build/line.so build/header.so build/record.so
	$(CC) $(CFLAGS) -o $@ $< tests/line.S -Lbuild -l:line.so -l:header.so -l:record.so -Wl,-rpath,'$$ORIGIN'
.PHONY: line-traces
line-traces: build/line-test
	build/line-test build/{prime,hol_lib,first-pruned,multi}.50

build/header.o: src/header.S | build
	$(CC) -c -o $@ $<
build/header.so: build/header.o
	$(CC) -shared -nostdlib -o $@ $<

build/linecode.bin: build/line.o
	objcopy -O binary -j .text $< $@
build/record.o: src/record.S build/linecode.bin
	$(CC) -c -o $@ $<
build/record.so: build/record.o
	$(CC) -shared -nostdlib -o $@ $<

build/recordcode.bin: build/record.o
	objcopy -O binary -j .text $< $@
build/headercode.bin: build/header.o
	objcopy -O binary -j .text $< $@
build/drive.o: src/drive.S build/headercode.bin build/recordcode.bin
	$(CC) -c -o $@ $<
build/rawdrive.bin: build/drive.o
	objcopy -O binary -j .text $< $@
build/drive-test: tests/drive.c tests/drive.S build/rawdrive.bin
	$(CC) $(CFLAGS) -o $@ $< tests/drive.S

define wrap_payload
build/payload$(1).bin: build/$(2).o
	objcopy -O binary -j .text $$< $$@
build/wrap$(1).o: src/wrap.S src/layout.h build/payload$(1).bin
	$$(CC) -c -DHT_SYMBOL=ht_wrap$(1) -DHT_OP=$(3) -DHT_PAYLOAD='"build/payload$(1).bin"' -o $$@ $$<
build/wrap$(1).bin: build/wrap$(1).o
	objcopy -O binary -j .text $$< $$@
endef
$(eval $(call wrap_payload,a,tyvar,97))
$(eval $(call wrap_payload,b,constructor,98))
$(eval $(call wrap_payload,c,constant,99))
$(eval $(call wrap_payload,d,variable,100))
$(eval $(call wrap_payload,q,qvar,100))
$(eval $(call wrap_payload,e,extendcomb,101))
$(eval $(call wrap_payload,f,extendabs,102))
build/dispatch.o: src/dispatch.S $(foreach op,a b c d e f,build/wrap$(op).bin)
	$(CC) -c -o $@ $<
build/dispatch.bin: build/dispatch.o
	objcopy -O binary -j .text $< $@

build/duocode.bin: build/duo.o
	objcopy -O binary -j .text $< $@
build/fixed.o: src/fixed.S src/rules.h src/layout.h build/duocode.bin build/slotcode.bin
	$(CC) -c -o $@ $<
build/rawfixed.bin: build/fixed.o
	objcopy -O binary -j .text $< $@

build/fixed-test: tests/fixed.c tests/fixed.S src/inst.h src/claims.h src/project.h src/rules.h build/rawsub.bin src/layout.h build/rawdrive.bin build/dispatch.bin build/rawfixed.bin src/classes.S build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -o $@ tests/fixed.c tests/fixed.S src/classes.S

build/series.o: src/series.S build/slotcode.bin
	$(CC) -c -o $@ $<
build/seriescode.bin: build/series.o
	objcopy -O binary -j .text $< $@
build/sequence.o: src/sequence.S build/seriescode.bin
	$(CC) -c -o $@ $<
build/sequence.so: build/sequence.o build/digits.bin build/short.bin src/classes.S
	$(CC) -shared -nostdlib -o $@ $< src/classes.S

build/rawsequence.bin: build/sequence.o
	objcopy -O binary -j .text $< $@
build/sub.o: src/sub.S src/inst.h src/claims.h src/project.h src/rules.h src/layout.h build/rawsequence.bin build/slotcode.bin
	$(CC) -c -o $@ $<
build/rawsub.bin: build/sub.o
	objcopy -O binary -j .text $< $@
	tail -c $$(wc -c < build/rawsequence.bin) $@ | cmp - build/rawsequence.bin

.PHONY: claim-order
claim-order:
	python3 benchmark/claim_order.py tests/{pure,order,collapse}.50 build/{prime,hol_lib}.50 >build/claim-order.json
	cmp build/claim-order.json benchmark/claim-order.json

.PHONY: candle-setup candle-prime candle-segment candle-pruned
candle-setup:
	scripts/candle.sh
candle-prime candle-segment candle-pruned:
	CPU=$${CPU:-18} python3 benchmark/candle/probe.py $(@:candle-%=%)

build/claims.o: src/claims.S src/claims.h src/rules.h src/layout.h build/rawsequence.bin
	$(CC) -c -o $@ $<
build/rawclaims.bin: build/claims.o
	objcopy -O binary -j .text $< $@
	tail -c $$(wc -c < build/rawsequence.bin) $@ | cmp - build/rawsequence.bin
build/unary: src/unary_launch.c src/unary.S src/classes.S src/claims.h src/rules.h src/layout.h build/rawdrive.bin build/dispatch.bin build/rawfixed.bin build/rawclaims.bin build/rawtarget.bin build/rawassume.bin build/rawrb.bin build/rawdeny.bin build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -o $@ src/unary_launch.c src/unary.S src/classes.S
build/claims-test: build/rawdeny.bin build/rawrb.bin src/unary.S build/rawassume.bin build/rawtarget.bin tests/claims.c tests/claims.S src/claims.h src/rules.h src/layout.h build/rawclaims.bin build/rawdrive.bin build/dispatch.bin build/rawfixed.bin src/classes.S build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -o $@ tests/claims.c tests/claims.S src/unary.S src/classes.S

build/goal.o: src/goal.S src/layout.h | build
	$(CC) -c -o $@ $<
build/rawgoal.bin: build/goal.o
	objcopy -O binary -j .text $< $@
build/deny.o: src/deny.S
	$(CC) -c -o $@ $<
build/rawdeny.bin: build/deny.o
	objcopy -O binary -j .text $< $@
build/equation.o: src/equation.S
	$(CC) -c -o $@ $<
build/rawequation.bin: build/equation.o
	objcopy -O binary -j .text $< $@
build/rb.o: src/rb.S src/claims.h src/rules.h src/layout.h build/rawequation.bin
	$(CC) -c -o $@ $<
build/rawrb.bin: build/rb.o
	objcopy -O binary -j .text $< $@
build/assume.o: src/assume.S src/claims.h src/rules.h src/layout.h
	$(CC) -c -o $@ $<
build/rawassume.bin: build/assume.o
	objcopy -O binary -j .text $< $@
build/target.o: src/target.S src/claims.h src/rules.h src/layout.h build/rawgoal.bin
	$(CC) -c -o $@ $<
build/rawtarget.bin: build/target.o
	objcopy -O binary -j .text $< $@
	tail -c $$(wc -c < build/rawgoal.bin) $@ | cmp - build/rawgoal.bin

.PHONY: projection-test projection-benchmark
build/project: benchmark/projection/project.c | build
	gcc -O3 -Wall -Wextra -Werror -o $@ $<

projection-test: build/project
	python3 benchmark/projection/extract.py tests/{eight,pure,order,collapse}.50 build/prime.50
	python3 benchmark/projection/test.py

projection-benchmark: build/project
	python3 benchmark/projection/extract.py build/prime.50 build/flt/run/seg.0001.50 build/first-pruned.50
	CPU=$${CPU:-18} python3 benchmark/projection/run.py build/prime.50 build/flt/run/seg.0001.50 build/first-pruned.50 >build/projection.json

build/merge.o: src/merge.S | build
	$(CC) -c -o $@ $<
build/rawmerge.bin: build/merge.o
	objcopy -O binary --only-section=.text $< $@
build/merge-test: tests/merge.c build/linked-merge.o
	$(CC) $(CFLAGS) -o $@ $^

build/project-merge: benchmark/projection/project.c build/linked-merge.o build/rawmerge.bin
	gcc -O3 -Wall -Wextra -Werror -DHT_CHECK_MERGE -o $@ $< build/linked-merge.o
	objcopy -O binary -j .ht_merge $@ build/project-merge.bin
	cmp build/rawmerge.bin build/project-merge.bin

.PHONY: projection-merge
projection-merge: build/project-merge
	python3 benchmark/projection/extract.py build/prime.50 build/flt/run/seg.0001.50 build/first-pruned.50
	for trace in prime.50 seg.0001.50 first-pruned.50; do \
	  taskset -c $${CPU:-18} build/project-merge skip build/$$trace.proj || exit 1; done

build/lintern.o: src/lintern.S src/project.h src/layout.h build/bindcode.bin
	$(CC) -c -o $@ $<
build/rawlintern.bin: build/lintern.o
	objcopy -O binary -j .text $< $@
	tail -c $$(wc -c < build/bindcode.bin) $@ | cmp - build/bindcode.bin
build/close.o: src/close.S src/project.h src/layout.h build/rawlintern.bin
	$(CC) -c -o $@ $<
build/rawclose.bin: build/close.o
	objcopy -O binary -j .text $< $@
	tail -c $$(wc -c < build/rawlintern.bin) $@ | cmp - build/rawlintern.bin
build/project.o: src/project.S src/project.h src/layout.h build/rawclose.bin build/rawlintern.bin
	$(CC) -c -o $@ $<
build/rawproject.bin: build/project.o
	objcopy -O binary -j .text $< $@
	cat build/rawclose.bin build/rawlintern.bin | cmp - <(tail -c $$(cat build/rawclose.bin build/rawlintern.bin | wc -c) $@)
build/mask_close.o: src/close.S src/project.h src/layout.h build/rawlintern.bin
	$(CC) -DHT_MASK_PROJECT -c -o $@ $<
build/mask_close.bin: build/mask_close.o
	objcopy -O binary -j .text $< $@
	tail -c 123 $@ | cmp - build/rawlintern.bin
build/mask_project.o: src/project.S src/project.h src/layout.h build/mask_close.bin
	$(CC) -DHT_MASK_PROJECT -c -o $@ $<
build/mask_project.bin: build/mask_project.o
	objcopy -O binary -j .text $< $@
	test "$$(wc -c < $@)" -eq 744
	dd if=$@ bs=1 skip=332 count=374 status=none | cmp - build/mask_close.bin
build/project.so: build/project.o
	$(CC) -shared -nostdlib -o $@ $<

build/project-diff: benchmark/projection/project.c benchmark/projection/x86.h benchmark/projection/pages.h src/project.h build/linked-project.o build/rawproject.bin build/linked-bind.o build/bindcode.bin
	$(CC) $(CFLAGS) -D_DEFAULT_SOURCE -DHT_CHECK_PROJECT -o $@ $< build/linked-project.o build/linked-bind.o
	objcopy -O binary -j .ht_project $@ build/project-diff.bin
	cmp build/rawproject.bin build/project-diff.bin
	objcopy -O binary -j .ht_bind $@ build/project-bind.bin
	cmp build/bindcode.bin build/project-bind.bin

.PHONY: projection-diff
projection-diff: build/project-diff
	python3 benchmark/projection/extract.py build/prime.50 build/flt/run/seg.0001.50 build/first-pruned.50
	for trace in prime.50 seg.0001.50 first-pruned.50; do \
	  taskset -c $${CPU:-18} build/project-diff skip build/$$trace.proj || exit 1; done

build/alpha.o: src/alpha.S src/project.h src/layout.h build/rawproject.bin
	$(CC) -c -o $@ $<
build/rawalpha.bin: build/alpha.o
	objcopy -O binary -j .text $< $@
	tail -c $$(wc -c < build/rawproject.bin) $@ | cmp - build/rawproject.bin
build/alpha.so: build/alpha.o
	$(CC) -shared -nostdlib -o $@ $<

build/precache.o: src/precache.S src/claims.h src/rules.h src/layout.h build/rawproject.bin
	$(CC) -c -o $@ $<
build/rawprecache.bin: build/precache.o
	objcopy -O binary -j .text $< $@
	tail -c $$(wc -c < build/rawproject.bin) $@ | cmp - build/rawproject.bin
build/refl.o: src/refl.S src/claims.h src/rules.h src/layout.h src/project.h build/rawequation.bin
	$(CC) -c -o $@ $<
build/rawrefl.bin: build/refl.o
	objcopy -O binary -j .text $< $@
CACHED_PARTS = build/rawdrive.bin build/dispatch.bin build/rawfixed.bin build/rawclaims.bin \
               build/rawtarget.bin build/rawprecache.bin build/rawrefl.bin build/rawassume.bin \
               build/rawrb.bin build/rawdeny.bin
build/cached: src/unary_launch.c src/cached.S src/classes.S src/claims.h src/rules.h src/layout.h src/project.h $(CACHED_PARTS) build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -DHT_CACHED -o $@ src/unary_launch.c src/cached.S src/classes.S
	objcopy -O binary -j .ht_cached $@ build/cached.bin
	cat $(CACHED_PARTS) | cmp - build/cached.bin
	objcopy -O binary -j .ht_classes $@ build/cachedclasses.bin
	cat build/digits.bin build/short.bin | cmp - build/cachedclasses.bin

build/project-order: benchmark/projection/project.c benchmark/projection/order.h | build
	$(CC) $(CFLAGS) -DHT_CHECK_ORDER -o $@ $<

.PHONY: projection-order
projection-order: build/project-order
	python3 benchmark/projection/extract.py build/prime.50 build/flt/run/seg.0001.50 build/first-pruned.50
	for trace in prime.50 seg.0001.50 first-pruned.50; do \
	  taskset -c $${CPU:-18} build/project-order skip build/$$trace.proj || exit 1; done
	taskset -c $${CPU:-18} python3 benchmark/projection/widths.py build/{prime,seg.0001,first-pruned}.50.proj

build/weave.o: src/weave.S | build
	$(CC) -c -o $@ $<
build/rawweave.bin: build/weave.o
	objcopy -O binary -j .text $< $@
build/weave-test: tests/weave.c tests/weave.S build/linked-weave.o build/rawweave.bin
	$(CC) $(CFLAGS) -o $@ tests/weave.c tests/weave.S build/linked-weave.o
	objcopy -O binary -j .ht_weave $@ build/test-weave.bin
	cmp build/rawweave.bin build/test-weave.bin

build/unique.o: src/unique.S src/claims.h src/rules.h src/layout.h | build
	$(CC) -c -o $@ $<
build/rawunique.bin: build/unique.o
	objcopy -O binary -j .text $< $@
build/unique-test: tests/unique.c tests/unique.S build/rawunique.bin
	$(CC) $(CFLAGS) -o $@ tests/unique.c tests/unique.S
	objcopy -O binary -j .text $@ build/test-unique.bin
	python3 -c 'from pathlib import Path as P; assert P("build/test-unique.bin").read_bytes().count(P("build/rawunique.bin").read_bytes()) == 1'

build/setopen.o build/setpair.o: build/%.o: src/%.S src/claims.h src/rules.h src/layout.h src/project.h | build
	$(CC) -c -o $@ $<
build/rawsetopen.bin build/rawsetpair.bin: build/raw%.bin: build/%.o
	objcopy -O binary -j .text $< $@

SETS_PARTS = build/rawsetopen.bin build/rawunique.bin build/rawsetpair.bin build/rawweave.bin
build/rawsets.bin: $(SETS_PARTS)
	cat $^ >$@
build/sets-test: tests/sets.c tests/sets.S tests/sets.h build/rawsets.bin
	$(CC) $(CFLAGS) -o $@ tests/sets.c tests/sets.S
	objcopy -O binary -j .ht_sets $@ build/test-sets.bin
	cmp build/rawsets.bin build/test-sets.bin

build/project-sets: benchmark/projection/project.c benchmark/projection/sets.h tests/sets.S tests/sets.h build/rawsets.bin
	$(CC) $(CFLAGS) -DHT_CHECK_ARCHIVE -o $@ $< tests/sets.S
	objcopy -O binary -j .ht_sets $@ build/project-sets.bin
	cmp build/rawsets.bin build/project-sets.bin

.PHONY: projection-sets
projection-sets: build/project-sets
	python3 benchmark/projection/extract.py build/prime.50 build/flt/run/seg.0001.50 build/first-pruned.50
	for trace in prime.50 seg.0001.50 first-pruned.50; do \
	  taskset -c $${CPU:-18} build/project-sets skip build/$$trace.proj || exit 1; done

build/triple.o build/twice.o: build/%.o: src/%.S src/claims.h src/rules.h src/layout.h src/project.h | build
	$(CC) -c -o $@ $<
build/rawtriple.bin build/rawtwice.bin: build/raw%.bin: build/%.o
	objcopy -O binary -j .text $< $@

build/orient.o: src/orient.S src/claims.h src/rules.h src/layout.h | build
	$(CC) -c -o $@ $<
build/raworient.bin: build/orient.o
	objcopy -O binary -j .text $< $@

build/bodydeduct.bin: build/rawtriple.bin build/rawequation.bin build/rawtwice.bin build/rawsets.bin
	cat $^ >$@
build/bodyeqmp.bin: build/rawtriple.bin build/raworient.bin build/rawequation.bin build/rawtwice.bin build/rawsets.bin
	cat $^ >$@
build/guarddeduct.o: OPCODE=90
build/guardeqmp.o: OPCODE=80
build/guard%.o: src/guard.S build/body%.bin src/claims.h src/rules.h src/layout.h
	$(CC) -c -DOPCODE=$(OPCODE) -DBODY_BYTES=$$(wc -c <build/body$*.bin) -o $@ $<
build/rawguard%.bin: build/guard%.o
	objcopy -O binary -j .text $< $@
build/rawdeduct.bin build/raweqmp.bin: build/raw%.bin: build/rawguard%.bin build/body%.bin
	cat $^ >$@
.PRECIOUS: build/guard%.o build/rawguard%.bin

INFERENCE_PARTS = build/rawdrive.bin build/dispatch.bin build/rawfixed.bin build/rawclaims.bin \
                  build/rawtarget.bin build/rawprecache.bin build/raweqmp.bin build/rawdeduct.bin \
                  build/rawrefl.bin build/rawassume.bin build/rawrb.bin build/rawdeny.bin
build/inference: src/unary_launch.c src/inference.S src/classes.S src/claims.h src/rules.h src/layout.h src/project.h $(INFERENCE_PARTS) build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -DHT_CACHED -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ build/inference.bin
	cat $(INFERENCE_PARTS) | cmp - build/inference.bin
	objcopy -O binary -j .ht_classes $@ build/inferenceclasses.bin
	cat build/digits.bin build/short.bin | cmp - build/inferenceclasses.bin

build/visit.o build/holdclaim.o build/holdleft.o build/trans.o: build/%.o: src/%.S | build
	$(CC) -c -o $@ $<
build/rawvisit.bin build/rawholdclaim.bin build/rawholdleft.bin build/rawtrans.bin: build/raw%.bin: build/%.o
	objcopy -O binary -j .text $< $@
build/rawequations.bin: build/rawequation.bin build/rawholdclaim.bin build/rawholdleft.bin
	cat $< build/rawholdclaim.bin $< build/rawholdleft.bin $< >$@
build/bodytrans.bin: build/rawtriple.bin build/rawequations.bin build/rawtrans.bin build/rawsets.bin
	cat $^ >$@
build/guardtrans.o: OPCODE=86
build/rawtransrule.bin: build/rawguardtrans.bin build/bodytrans.bin
	cat $^ >$@

build/mkcomb.o: src/mkcomb.S | build
	$(CC) -c -o $@ $<
build/rawmkcomb.bin: build/mkcomb.o
	objcopy -O binary -j .text $< $@
build/bodymkcomb.bin: build/rawtriple.bin build/rawequations.bin build/rawmkcomb.bin build/rawsets.bin
	cat $^ >$@
build/guardmkcomb.o: OPCODE=69
build/rawmkcombrule.bin: build/rawguardmkcomb.bin build/bodymkcomb.bin
	cat $^ >$@

SEVEN_PARTS = $(subst build/raweqmp.bin,build/rawtransrule.bin build/rawmkcombrule.bin build/raweqmp.bin,$(INFERENCE_PARTS))
build/seven: src/unary_launch.c src/inference.S src/classes.S src/claims.h src/rules.h src/layout.h src/project.h $(SEVEN_PARTS) build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -DHT_CACHED -DHT_SEVEN -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ build/seven.bin
	cat $(SEVEN_PARTS) | cmp - build/seven.bin
	objcopy -O binary -j .ht_classes $@ build/sevenclasses.bin
	cat build/digits.bin build/short.bin | cmp - build/sevenclasses.bin

build/project-visit: benchmark/projection/project.c benchmark/projection/visit.h tests/visit.S build/rawvisit.bin
	$(CC) $(CFLAGS) -DHT_CHECK_VISIT -o $@ $< tests/visit.S
	objcopy -O binary -j .ht_visit $@ build/project-visit.bin
	head -c 140 build/project-visit.bin | cmp - build/rawvisit.bin

.PHONY: projection-visit
projection-visit: build/project-visit
	python3 benchmark/projection/extract.py build/prime.50 build/flt/run/seg.0001.50 build/first-pruned.50
	for trace in prime.50 seg.0001.50 first-pruned.50; do \
	  taskset -c $${CPU:-18} build/project-visit named build/$$trace.proj || exit 1; done

build/visit-test: tests/visit.c tests/visit.S build/rawvisit.bin
	$(CC) $(CFLAGS) -o $@ tests/visit.c tests/visit.S
	objcopy -O binary -j .ht_visit $@ build/test-visit.bin
	head -c 140 build/test-visit.bin | cmp - build/rawvisit.bin

build/absopen.o: src/absopen.S src/claims.h src/rules.h src/layout.h | build
	$(CC) -c -o $@ $<
build/rawabsopen.bin: build/absopen.o
	objcopy -O binary -j .text $< $@
build/rawfree.bin: build/rawabsopen.bin build/rawvisit.bin
	cat $^ >$@

build/setone.o: src/setone.S src/claims.h src/rules.h src/layout.h | build
	$(CC) -c -o $@ $<
build/rawsetone.bin: build/setone.o
	objcopy -O binary -j .text $< $@
build/rawabssets.bin: build/rawsetopen.bin build/rawunique.bin build/rawsetone.bin build/rawweave.bin
	cat $^ >$@

build/absload.o build/absmatch.o: build/%.o: src/%.S src/claims.h src/rules.h src/layout.h | build
	$(CC) -c -o $@ $<
build/rawabsload.bin build/rawabsmatch.bin: build/raw%.bin: build/%.o
	objcopy -O binary -j .text $< $@
build/bodyabs.bin: build/rawabsload.bin build/rawequation.bin build/rawholdclaim.bin build/rawabsmatch.bin build/rawabssets.bin
	cat $< build/rawequation.bin build/rawholdclaim.bin build/rawequation.bin build/rawabsmatch.bin build/rawabssets.bin >$@
build/guardabs.o: OPCODE=70
build/rawabsrule.bin: build/rawguardabs.bin build/bodyabs.bin
	cat $^ >$@

EIGHT_PARTS = $(subst build/rawprecache.bin,build/rawfree.bin build/rawprecache.bin build/rawabsrule.bin,$(SEVEN_PARTS))
build/eight: src/unary_launch.c src/inference.S src/classes.S src/claims.h src/rules.h src/layout.h src/project.h $(EIGHT_PARTS) build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -DHT_CACHED -DHT_SEVEN -DHT_EIGHT -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ build/eight.bin
	cat $(EIGHT_PARTS) | cmp - build/eight.bin
	objcopy -O binary -j .ht_classes $@ build/eightclasses.bin
	cat build/digits.bin build/short.bin | cmp - build/eightclasses.bin

build/eight-large: build/eight
	$(CC) $(CFLAGS) -DHT_CACHED -DHT_SEVEN -DHT_EIGHT -DHT_LARGE -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cmp $@.bin build/eight.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cmp $@.classes build/eightclasses.bin

.PHONY: eight-large
eight-large: build/eight-large build/measure
	CPU=$${CPU:-18} python3 tests/large.py --segment >build/eight-large.json

.PHONY: eight-benchmark compact
eight-benchmark: build/eight build/measure
	CPU=$${CPU:-18} python3 benchmark/eight.py >build/eight.json
compact:
	CPU=$${CPU:-18} scripts/compact.sh

build/project-inst: benchmark/projection/project.c benchmark/projection/inst.h | build
	$(CC) $(CFLAGS) -DHT_CHECK_INST -o $@ $<

.PHONY: projection-inst
projection-inst: build/project-inst
	python3 benchmark/projection/extract.py --inst tests/{pure,collapse}.50 build/prime.50 build/flt/run/seg.0001.50 build/first-pruned.50
	CPU=$${CPU:-18} python3 benchmark/projection/inst.py tests/{pure,collapse}.50 build/prime.50 build/flt/run/seg.0001.50 build/first-pruned.50 >build/inst.json

build/smatch.o: src/smatch.S | build
	$(CC) -c -o $@ $<
build/rawsmatch.bin: build/smatch.o
	objcopy -O binary -j .text $< $@
build/project-smatch: benchmark/projection/project.c benchmark/projection/inst.h benchmark/projection/smatch.h src/layout.h tests/smatch.S build/rawsmatch.bin
	$(CC) $(CFLAGS) -DHT_CHECK_INST -DHT_CHECK_SMATCH -o $@ $< tests/smatch.S
	objcopy -O binary -j .ht_smatch $@ build/project-smatch.bin
	cmp build/project-smatch.bin build/rawsmatch.bin
.PHONY: projection-smatch
projection-smatch: build/project-smatch
	python3 benchmark/projection/extract.py --inst tests/{pure,collapse}.50 build/prime.50 build/flt/run/seg.0001.50 build/first-pruned.50
	for trace in pure.50 collapse.50 prime.50 seg.0001.50 first-pruned.50; do \
	  HT_MUTATE=1 taskset -c $${CPU:-18} build/project-smatch skip build/$$trace.inst || exit 1; done
build/smatch-test: tests/smatch.c src/layout.h tests/smatch.S build/rawsmatch.bin
	$(CC) $(CFLAGS) -o $@ $< tests/smatch.S
	objcopy -O binary -j .ht_smatch $@ build/test-smatch.bin
	cmp build/test-smatch.bin build/rawsmatch.bin

build/sbind.o: src/sbind.S | build
	$(CC) -c -o $@ $<
build/rawsbind.bin: build/sbind.o
	objcopy -O binary -j .text $< $@
build/sbind-test: tests/sbind.c src/layout.h tests/sbind.S tests/smatch.S build/rawsbind.bin build/rawsmatch.bin
	$(CC) $(CFLAGS) -o $@ $< tests/sbind.S tests/smatch.S
	objcopy -O binary -j .ht_sbind $@ build/test-sbind.bin
	head -c 96 build/test-sbind.bin | cmp - build/rawsbind.bin
	objcopy -O binary -j .ht_smatch $@ build/test-sbind-match.bin
	cmp build/test-sbind-match.bin build/rawsmatch.bin

build/scompare.o: src/scompare.S src/claims.h src/project.h src/rules.h src/layout.h build/rawsmatch.bin
	$(CC) -c -o $@ $<
build/scover.o: src/scover.S build/rawscompare.bin
	$(CC) -c -o $@ $<
build/sclaim.o: src/sclaim.S build/rawscover.bin
	$(CC) -c -o $@ $<
build/rawscompare.bin build/rawscover.bin build/rawsclaim.bin: build/raw%.bin: build/%.o
	objcopy -O binary -j .text $< $@

build/project-sclaim: benchmark/projection/project.c benchmark/projection/inst.h benchmark/projection/smatch.h benchmark/projection/sclaim.h src/layout.h tests/smatch.S tests/sclaim.S build/rawsclaim.bin
	$(CC) $(CFLAGS) -DHT_CHECK_INST -DHT_CHECK_SMATCH -DHT_CHECK_SCLAIM -o $@ $< tests/smatch.S tests/sclaim.S
	objcopy -O binary -j .ht_sclaim $@ build/project-sclaim.bin
	cmp build/project-sclaim.bin build/rawsclaim.bin
.PHONY: projection-sclaim
projection-sclaim: build/project-sclaim
	python3 benchmark/projection/extract.py --inst tests/{pure,collapse}.50 build/prime.50 build/flt/run/seg.0001.50 build/first-pruned.50
	for trace in pure.50 collapse.50 prime.50 seg.0001.50 first-pruned.50; do \
	  HT_MUTATE=1 taskset -c $${CPU:-18} build/project-sclaim skip build/$$trace.inst || exit 1; done
build/sclaim-test: tests/sclaim.c tests/sclaim.S src/layout.h build/rawsclaim.bin
	$(CC) $(CFLAGS) -o $@ $< tests/sclaim.S
	objcopy -O binary -j .ht_sclaim $@ build/test-sclaim.bin
	cmp build/test-sclaim.bin build/rawsclaim.bin

INST_HEADERS = src/inst.h src/claims.h src/project.h src/rules.h src/layout.h
build/sopen.o build/sranges.o: build/%.o: src/%.S $(INST_HEADERS) | build
	$(CC) -c -o $@ $<
build/rawsopen.bin build/rawsranges.bin: build/raw%.bin: build/%.o
	objcopy -O binary -j .text $< $@
build/rawsrule.bin: build/rawsetopen.bin build/rawunique.bin build/rawsopen.bin build/rawsbind.bin build/rawsranges.bin build/rawsclaim.bin
	cat $^ >$@
build/srule-test: tests/srule.c tests/srule.S $(INST_HEADERS) build/rawsrule.bin
	$(CC) $(CFLAGS) -o $@ $< tests/srule.S
	objcopy -O binary -j .ht_srule $@ build/test-srule.bin
	cmp build/test-srule.bin build/rawsrule.bin

build/bodyinst.bin: build/rawsrule.bin
	cp $< $@
build/guardinst.o: OPCODE=83
NINE_PARTS = $(subst build/rawabsrule.bin,build/rawguardinst.bin build/rawsrule.bin build/rawabsrule.bin,$(subst build/rawclaims.bin,build/rawsub.bin build/rawclaims.bin,$(EIGHT_PARTS)))
build/nine: src/unary_launch.c src/inference.S src/classes.S $(INST_HEADERS) $(NINE_PARTS) build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -DHT_CACHED -DHT_SEVEN -DHT_EIGHT -DHT_NINE -DHT_LARGE -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cat $(NINE_PARTS) | cmp - $@.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cat build/digits.bin build/short.bin | cmp - $@.classes

.PHONY: nine-benchmark
nine-benchmark: build/nine build/measure
	CPU=$${CPU:-18} python3 benchmark/nine.py >build/nine.json

build/tmatch.o: src/tmatch.S | build
	$(CC) -c -o $@ $<
build/rawtmatch.bin: build/tmatch.o
	objcopy -O binary -j .text $< $@
build/tmatch-test: tests/tmatch.c src/layout.h tests/tmatch.S build/rawtmatch.bin
	$(CC) $(CFLAGS) -o $@ $< tests/tmatch.S
	objcopy -O binary -j .ht_tmatch $@ build/test-tmatch.bin
	cmp build/test-tmatch.bin build/rawtmatch.bin

# The same scan calls a different image comparator at offset 197.
build/rawtclaim.bin: build/rawsclaim.bin build/rawtmatch.bin
	{ head -c 197 $< && cat build/rawtmatch.bin; } >$@
build/tclaim-test: tests/tclaim.c tests/sclaim.S src/layout.h build/rawtclaim.bin
	$(CC) $(CFLAGS) -DHT_TEST_TYPE -o $@ $< tests/sclaim.S
	objcopy -O binary -j .ht_sclaim $@ build/test-tclaim.bin
	cmp build/test-tclaim.bin build/rawtclaim.bin

build/tbind.o: src/tbind.S | build
	$(CC) -c -o $@ $<
build/rawtbind.bin: build/tbind.o
	objcopy -O binary -j .text $< $@

build/topen.o: src/sopen.S $(INST_HEADERS) | build
	$(CC) -DHT_TYPE -c -o $@ $<
build/tranges.o: src/sranges.S $(INST_HEADERS) | build
	$(CC) -DHT_TYPE -c -o $@ $<
build/rawtopen.bin build/rawtranges.bin: build/raw%.bin: build/%.o
	objcopy -O binary -j .text $< $@
build/rawtrule.bin: build/rawsetopen.bin build/rawunique.bin build/rawtopen.bin build/rawtbind.bin build/rawtranges.bin build/rawtclaim.bin
	cat $^ >$@

build/bodytypeinst.bin: build/rawtrule.bin
	cp $< $@
build/guardtypeinst.o: OPCODE=84
TEN_PARTS = $(subst build/rawguardinst.bin,build/rawguardtypeinst.bin build/rawtrule.bin build/rawguardinst.bin,$(NINE_PARTS))
build/ten: src/unary_launch.c src/inference.S src/classes.S $(INST_HEADERS) $(TEN_PARTS) build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -DHT_CACHED -DHT_SEVEN -DHT_EIGHT -DHT_NINE -DHT_TEN -DHT_LARGE -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cat $(TEN_PARTS) | cmp - $@.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cat build/digits.bin build/short.bin | cmp - $@.classes

.PHONY: ten-benchmark
ten-benchmark: build/ten build/measure
	CPU=$${CPU:-18} python3 benchmark/nine.py --driver ten >build/ten.json

build/slash.o: src/slash.S src/exports.h $(INST_HEADERS) build/slotcode.bin build/namecode.bin
	$(CC) -c -o $@ $<
build/rawslash.bin: build/slash.o
	objcopy -O binary -j .text $< $@

build/exportdrive.o: src/drive.S build/headercode.bin build/recordcode.bin
	$(CC) -DHT_EXPORTS_DRIVER -c -o $@ $<
build/exportgate.o: src/exportgate.S
	$(CC) -c -o $@ $<
build/rawexportdrive.bin build/rawexportgate.bin: build/raw%.bin: build/%.o
	objcopy -O binary -j .text $< $@
EXPORT_PARTS = $(subst build/rawdrive.bin,build/rawexportdrive.bin,$(TEN_PARTS)) build/rawexportgate.bin build/rawslash.bin
build/exports: src/unary_launch.c src/inference.S src/classes.S src/exports.h $(INST_HEADERS) $(EXPORT_PARTS) build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -DHT_CACHED -DHT_SEVEN -DHT_EIGHT -DHT_NINE -DHT_TEN -DHT_LARGE -DHT_EXPORTS_DRIVER -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cat $(EXPORT_PARTS) | cmp - $@.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cat build/digits.bin build/short.bin | cmp - $@.classes

build/expect.o: src/expect.S src/layout.h | build
	$(CC) -c -o $@ $<
build/rawexpect.bin: build/expect.o
	objcopy -O binary -j .text $< $@
	test "$$(wc -c <$@)" = 316
build/specified.o: src/target.S src/claims.h src/rules.h src/layout.h build/rawexpect.bin
	$(CC) -DHT_EXPECT_DRIVER -c -o $@ $<
build/rawspecified.bin: build/specified.o
	objcopy -O binary -j .text $< $@
	tail -c 316 $@ | cmp - build/rawexpect.bin
SPECIFIED_PARTS = $(subst build/rawtarget.bin,build/rawspecified.bin,$(EXPORT_PARTS))
build/specified: src/unary_launch.c src/inference.S src/classes.S src/exports.h $(INST_HEADERS) $(SPECIFIED_PARTS) build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -DHT_CACHED -DHT_SEVEN -DHT_EIGHT -DHT_NINE -DHT_TEN -DHT_LARGE -DHT_EXPORTS_DRIVER -DHT_EXPECT_DRIVER -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cat $(SPECIFIED_PARTS) | cmp - $@.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cat build/digits.bin build/short.bin | cmp - $@.classes

build/qvar-test: tests/qvar.c tests/qvar.S src/layout.h build/wrapq.bin src/classes.S build/digits.bin build/short.bin
	$(CC) $(CFLAGS) -o $@ $< tests/qvar.S src/classes.S

build/defhead.o: src/defhead.S | build
	$(CC) -c -o $@ $<
build/rawdefhead.bin: build/defhead.o
	objcopy -O binary -j .text $< $@
build/defhead.so: tests/defhead.S build/rawequation.bin build/rawdefhead.bin
	$(CC) -shared -nostdlib -o $@ $<

build/manifest.o: src/manifest.S src/opaque.h src/exports.h $(INST_HEADERS) | build
	$(CC) -c -o $@ $<
build/rawmanifest.bin: build/manifest.o
	objcopy -O binary -j .text $< $@
build/manifest.so: tests/manifest.S build/rawmanifest.bin
	$(CC) -shared -nostdlib -o $@ $<

build/seal.o: src/seal.S | build
	$(CC) -c -o $@ $<
build/rawseal.bin: build/seal.o
	objcopy -O binary -j .text $< $@
build/seal.so: tests/seal.S build/rawseal.bin
	$(CC) -shared -nostdlib -o $@ $<

build/scheme.o: src/scheme.S | build
	$(CC) -c -o $@ $<
build/rawscheme.bin: build/scheme.o
	objcopy -O binary -j .text $< $@
build/scheme.so: tests/scheme.S build/rawscheme.bin
	$(CC) -shared -nostdlib -o $@ $<

build/mono.h build/prex.h build/exists-unique.h: build/%.h: tests/%.tokens scripts/pins.py | build
	python3 scripts/pins.py $< $@
build/opaquedrive.o: src/drive.S build/headercode.bin build/recordcode.bin
	$(CC) -DHT_OPAQUE -c -o $@ $<
build/opaquegate.o: src/opaquegate.S src/fact.inc build/rawflex.bin build/rawequation.bin build/rawdefhead.bin build/rawseal.bin src/opaque.h src/exports.h $(INST_HEADERS) build/slotcode.bin build/wrapq.bin build/rawscheme.bin
	$(CC) -c -o $@ $<
build/rawopaquedrive.bin build/rawopaquegate.bin: build/raw%.bin: build/%.o
	objcopy -O binary -j .text $< $@
OPAQUE_PARTS = build/rawmanifest.bin $(subst build/rawexportdrive.bin,build/rawopaquedrive.bin,$(SPECIFIED_PARTS)) build/rawopaquegate.bin
OPAQUE_CFLAGS = -Ibuild -DHT_OPAQUE -DHT_CACHED -DHT_SEVEN -DHT_EIGHT -DHT_NINE -DHT_TEN -DHT_LARGE -DHT_EXPORTS_DRIVER -DHT_EXPECT_DRIVER
build/mono: src/unary_launch.c src/inference.S src/classes.S src/opaque.h src/exports.h $(INST_HEADERS) $(OPAQUE_PARTS) build/digits.bin build/short.bin build/mono.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cat $(OPAQUE_PARTS) | cmp - $@.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cat build/digits.bin build/short.bin | cmp - $@.classes

build/opaque-test: build/mono tests/pin_fixture.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -Itests -DHT_OPAQUE_TEST -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cmp build/mono.bin $@.bin

.PHONY: test-core
test-core: check core
	python3 tests/opaque.py --core
	python3 tests/basis.py
	python3 tests/classical.py

.PHONY: classical-benchmark basis-benchmark
classical-benchmark: core build/excluded-middle build/pair-exists build/mono build/measure
	python3 benchmark/core.py --excluded-middle >build/excluded-middle.json
	python3 benchmark/core.py --pair-exists >build/pair-exists.json

basis-benchmark: core build/basis build/mono build/measure
	CPU=$${CPU:-18} python3 benchmark/core.py --basis >build/basis.json

.PHONY: core-benchmark
core-benchmark: core build/mono build/measure
	CPU=$${CPU:-18} python3 benchmark/core.py >build/core.json

build/prex: build/mono build/prex.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_PREX -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cmp build/mono.bin $@.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cmp build/mono.classes $@.classes

build/exists-unique: build/mono build/exists-unique.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_EXISTS_UNIQUE -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cmp build/mono.bin $@.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cmp build/mono.classes $@.classes

.PHONY: test-prex replay-prex
test-prex: build/prex build/exists-unique core-fermat
	python3 tests/opaque.py --prex
replay-prex: core-fermat
	HT_REPLAY_PREX=1 scripts/replay.sh

.PHONY: prex-benchmark
prex-benchmark: core-fermat build/prex build/measure
	CPU=$${CPU:-18} python3 benchmark/core.py --prex >build/prex.json

.PHONY: unique-benchmark
unique-benchmark: core-fermat build/exists-unique build/measure
	CPU=$${CPU:-18} python3 benchmark/core.py --exists-unique >build/exists-unique.json

build/basis.h: tests/mono.tokens scripts/pins.py | build
	python3 scripts/pins.py $< $@ 5
build/flex.o: src/flex.S src/opaque.h src/exports.h $(INST_HEADERS) | build
	$(CC) -c -o $@ $<
build/rawflex.bin: build/flex.o
	objcopy -O binary -j .text $< $@
build/basis: src/unary_launch.c src/flex_hints.h src/inference.S src/classes.S src/opaque.h src/exports.h $(INST_HEADERS) $(OPAQUE_PARTS) build/digits.bin build/short.bin build/basis.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_FLEX -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cat $(OPAQUE_PARTS) | cmp - $@.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cat build/digits.bin build/short.bin | cmp - $@.classes

build/excluded-middle.h: tests/excluded-middle.tokens scripts/pins.py | build
	python3 scripts/pins.py $< $@
build/pair-exists.h: tests/pair-exists.tokens scripts/pins.py | build
	python3 scripts/pins.py $< $@ --aux
build/classical.h: tests/classical.tokens scripts/pins.py | build
	python3 scripts/pins.py $< $@ --classical
build/excluded-middle: build/excluded-middle.h
build/pair-exists: build/pair-exists.h
build/excluded-middle build/pair-exists: build/mono build/classical.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) $(if $(filter build/excluded-middle,$@),-DHT_MIDDLE,-DHT_PAIR_EXISTS) -o $@ src/unary_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cmp build/mono.bin $@.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cmp build/mono.classes $@.classes

.PHONY: test-join
build/join-fermat: benchmark/join-fermat.cpp | build
	$(CXX) -std=c++17 -O3 -Wall -Wextra -Werror -o $@ $<
build/retained: benchmark/retained.c build/holtrace-20261122/holtrace-prune.c | build
	$(CC) $(CFLAGS) -std=gnu17 -fwrapv -Ibuild/holtrace-20261122 $< build/holtrace-20261122/{in,out,maybesandbox}.c -o $@
build/claim-rules: benchmark/claim-rules.c | build
	$(CC) $(CFLAGS) $< -o $@
.PHONY: test-splice
test-splice: test-join build/sequents
	python3 tests/splice.py
test-join: build/join-fermat
	python3 tests/join.py

.PHONY: join-fermat prune-fermat verify-fermat verify-pruned verify-full
join-fermat: test-join
	CPU=$${CPU:-18} scripts/single.sh join
prune-fermat:
	CPU=$${CPU:-18} scripts/single.sh prune
verify-pruned: build/measure
	CPU=$${CPU:-18} scripts/single.sh verify-pruned
verify-full: build/measure
	CPU=$${CPU:-18} scripts/single.sh verify-full
verify-fermat: build/measure
	CPU=$${CPU:-18} scripts/single.sh verify

.PHONY: replay-single
replay-single:
	CPU=$${CPU:-18} scripts/replay-single.sh

build/witness.o: src/witness.S $(INST_HEADERS) | build
	$(CC) -c -o $@ $<
build/witness.so: build/witness.o
	$(CC) -shared -nostdlib -o $@ $<
build/trio.o: src/trio.S build/duocode.bin
	$(CC) -c -o $@ $<
build/rawwitness.bin build/rawtrio.bin: build/raw%.bin: build/%.o
	objcopy -O binary -j .text $< $@
build/ahead.o: src/ahead.S $(INST_HEADERS) build/rawwitness.bin build/rawtrio.bin
	$(CC) -c -o $@ $<
build/ahead.so: build/ahead.o tests/ahead.S src/classes.S build/digits.bin build/short.bin
	$(CC) -shared -nostdlib -o $@ build/ahead.o tests/ahead.S src/classes.S

build/tybuild.o: src/tybuild.S src/layout.h build/bindcode.bin
	$(CC) -c -o $@ $<
build/tybuild.bin: build/tybuild.o
	objcopy -O binary -j .text $< $@
build/tychain.o: src/tychain.S build/tybuild.bin
	$(CC) -c -o $@ $<
build/tychain.bin: build/tychain.o
	objcopy -O binary -j .text $< $@
build/tybuild.so: build/tybuild.o build/tychain.o build/tystamp.o build/ascheme.o tests/tybuild.S tests/tystamp.S tests/ascheme.S | build/tystamp.bin build/ascheme.bin
	$(CC) -shared -nostdlib -o $@ $^

build/typaram.o: src/typaram.S src/layout.h build/slotcode.bin
	$(CC) -c -o $@ $<
build/typaram.bin: build/typaram.o
	objcopy -O binary -j .text $< $@
build/typaram.so: build/typaram.o tests/typaram.S src/classes.S build/digits.bin build/short.bin
	$(CC) -shared -nostdlib -o $@ build/typaram.o tests/typaram.S src/classes.S

build/tylookup.o: src/tylookup.S | build
	$(CC) -c -o $@ $<
build/tylookup.bin: build/tylookup.o
	objcopy -O binary -j .text $< $@
build/tylookup.so: build/tylookup.o
	$(CC) -shared -nostdlib -o $@ $<

build/tyarity.o: src/tyarity.S build/slotcode.bin
	$(CC) -c -o $@ $<
build/tyarity.bin: build/tyarity.o
	objcopy -O binary -j .text $< $@
build/tyarity.so: build/tyarity.o src/classes.S build/digits.bin build/short.bin
	$(CC) -shared -nostdlib -o $@ build/tyarity.o src/classes.S

build/tyread.o: src/tyread.S src/layout.h build/tyarity.bin build/typaram.bin
	$(CC) -c -o $@ $<
build/tyread.bin: build/tyread.o
	objcopy -O binary -j .text $< $@
build/tyread.so: build/tyread.o tests/tyread.S
	$(CC) -shared -nostdlib -o $@ $^

build/tyresolve.o: src/tyresolve.S src/typed.h src/opaque.h $(INST_HEADERS) build/tychain.bin build/tylookup.bin build/tyread.bin
	$(CC) -c -o $@ $<
build/tyresolve.bin: build/tyresolve.o
	objcopy -O binary -j .text $< $@
build/tyresolve.so: build/tyresolve.o tests/tyresolve.S
	$(CC) -shared -nostdlib -o $@ $^

build/tycommit.o: src/tycommit.S src/layout.h | build
	$(CC) -c -o $@ $<
build/tycommit.bin: build/tycommit.o
	objcopy -O binary -j .text $< $@

build/tyextend.o: src/tyextend.S build/tycommit.bin build/tyresolve.bin
	$(CC) -c -o $@ $<
build/tyextend.bin: build/tyextend.o
	objcopy -O binary -j .text $< $@
build/tyextend.so: build/tyextend.o tests/tyextend.S
	$(CC) -shared -nostdlib -o $@ $^

build/bfull.o: src/bfull.S src/layout.h build/tyextend.bin build/tybuild.bin build/tyconcode.bin
	$(CC) -c -o $@ $<
build/bfull.bin: build/bfull.o
	objcopy -O binary -j .text $< $@
build/bfull.so: build/bfull.o tests/bfull.S
	$(CC) -shared -nostdlib -o $@ $^

build/dfield.o: src/dfield.S | build
	$(CC) -c -o $@ $<
build/dfield.bin: build/dfield.o
	objcopy -O binary -j .text $< $@
build/descriptor.o: src/descriptor.S build/dfield.bin
	$(CC) -c -o $@ $<
build/descriptor.bin: build/descriptor.o
	objcopy -O binary -j .text $< $@
build/descriptor.so: build/descriptor.o
	$(CC) -shared -nostdlib -o $@ $<

build/rahead.bin: build/ahead.o
	objcopy -O binary -j .text $< $@
build/aread.o: src/aread.S build/rahead.bin build/descriptor.bin
	$(CC) -c -o $@ $<
build/aread.bin: build/aread.o
	objcopy -O binary -j .text $< $@
build/aread.so: build/aread.o tests/aread.S
	$(CC) -shared -nostdlib -o $@ $^

build/apred.o: src/apred.S src/layout.h build/predicatecode.bin
	$(CC) -c -o $@ $<
build/apred.bin: build/apred.o
	objcopy -O binary -j .text $< $@
build/aintro.o: src/aintro.S build/apred.bin build/aread.bin
	$(CC) -c -o $@ $<
build/aintro.bin: build/aintro.o
	objcopy -O binary -j .text $< $@
build/aintro.so: build/aintro.o tests/aintro.S
	$(CC) -shared -nostdlib -o $@ $^

build/mention.o: src/mention.S | build
	$(CC) -c -o $@ $<
build/mention.bin: build/mention.o
	objcopy -O binary -j .text $< $@
build/mention.so: tests/mention.S build/mention.bin
	$(CC) -shared -nostdlib -o $@ $<

build/acover.o: src/acover.S build/rawseal.bin build/mention.bin | build
	$(CC) -c -o $@ $<
build/acover.bin: build/acover.o
	objcopy -O binary -j .text $< $@
build/acover.so: tests/acover.S build/acover.bin
	$(CC) -shared -nostdlib -o $@ $<

build/ordered.o: src/ordered.S | build
	$(CC) -c -o $@ $<
build/ordered.bin: build/ordered.o
	objcopy -O binary -j .text $< $@
build/ordered.so: build/ordered.o build/ordered.bin
	$(CC) -shared -nostdlib -o $@ $<

build/tvfind.o: src/tvfind.S | build
	$(CC) -c -o $@ $<
build/tvfind.bin: build/tvfind.o
	objcopy -O binary -j .text $< $@
build/tvfind.so: build/tvfind.o build/tvfind.bin
	$(CC) -shared -nostdlib -o $@ $<

build/tvargs.o: src/tvargs.S src/layout.h build/tvfind.bin | build
	$(CC) -c -o $@ $<
build/tvargs.bin: build/tvargs.o
	objcopy -O binary -j .text $< $@
build/tvargs.so: tests/tvargs.S build/tvargs.bin
	$(CC) -shared -nostdlib -o $@ $<

build/avector.o: src/avector.S build/tychain.bin build/ordered.bin build/tvargs.bin | build
	$(CC) -c -o $@ $<
build/avector.bin: build/avector.o
	objcopy -O binary -j .text $< $@
build/avector.so: tests/avector.S build/avector.bin
	$(CC) -shared -nostdlib -o $@ $<

build/apcheck.o: src/apcheck.S src/layout.h build/acover.bin | build
	$(CC) -c -o $@ $<
build/apcheck.bin: build/apcheck.o
	objcopy -O binary -j .text $< $@
build/aparam.o: src/aparam.S build/apcheck.bin build/avector.bin | build
	$(CC) -c -o $@ $<
build/aparam.bin: build/aparam.o
	objcopy -O binary -j .text $< $@
build/aparam.so: tests/aparam.S build/aparam.bin
	$(CC) -shared -nostdlib -o $@ $<

build/ajoin.o: src/ajoin.S build/aintro.bin build/aparam.bin | build
	$(CC) -c -o $@ $<
build/ajoin.bin: build/ajoin.o
	objcopy -O binary -j .text $< $@
build/ajoin.so: build/ajoin.o tests/ajoin.S
	$(CC) -shared -nostdlib -o $@ $^

build/opindex.o: src/opindex.S build/tokencode.bin
	$(CC) -c -o $@ $<
build/opindex.bin: build/opindex.o
	objcopy -O binary -j .text $< $@
build/opindex.so: build/opindex.o build/opindex.bin
	$(CC) -shared -nostdlib -o $@ $<

build/opfresh.o: src/opfresh.S
	$(CC) -c -o $@ $<
build/opfresh.bin: build/opfresh.o
	objcopy -O binary -j .text $< $@
build/opfresh.so: build/opfresh.o build/opfresh.bin
	$(CC) -shared -nostdlib -o $@ $<

build/apins.o: src/apins.S
	$(CC) -c -o $@ $<
build/apins.bin: build/apins.o
	objcopy -O binary -j .text $< $@
build/apins.so: build/apins.o build/apins.bin
	$(CC) -shared -nostdlib -o $@ $<

build/anames.o: src/anames.S src/typed.h src/opaque.h $(INST_HEADERS) build/apins.bin build/opfresh.bin build/opindex.bin | build
	$(CC) -c -o $@ $<
build/anames.bin: build/anames.o
	objcopy -O binary -j .text $< $@
build/anames.so: build/anames.o tests/anames.S build/anames.bin
	$(CC) -shared -nostdlib -o $@ build/anames.o tests/anames.S

build/acheck.o: src/acheck.S build/ajoin.bin build/anames.bin | build
	$(CC) -c -o $@ $<
build/acheck.bin: build/acheck.o
	objcopy -O binary -j .text $< $@
build/acheck.so: build/acheck.o tests/acheck.S build/acheck.bin
	$(CC) -shared -nostdlib -o $@ build/acheck.o tests/acheck.S

build/tyfun.o: src/tyfun.S build/tybuild.bin
	$(CC) -c -o $@ $<
build/tyfun.bin: build/tyfun.o
	objcopy -O binary -j .text $< $@
build/tystamp.o: src/tystamp.S build/tyfun.bin
	$(CC) -c -o $@ $<
build/tystamp.bin: build/tystamp.o
	objcopy -O binary -j .text $< $@
build/ascheme.o: src/ascheme.S build/tyfun.bin
	$(CC) -c -o $@ $<
build/ascheme.bin: build/ascheme.o
	objcopy -O binary -j .text $< $@

build/atypes.o: src/atypes.S src/typed.h src/opaque.h $(INST_HEADERS) build/tystamp.bin build/ascheme.bin
	$(CC) -c -o $@ $<
build/atypes.bin: build/atypes.o
	objcopy -O binary -j .text $< $@
build/atypes.so: build/atypes.o build/acheck.o build/ainstall.o build/bijlookup.o tests/atypes.S tests/ainsert.S | build/atypes.bin build/ainstall.bin build/bijlookup.bin
	$(CC) -shared -nostdlib -o $@ $^
build/ainsert.o: src/ainsert.S src/typed.h src/opaque.h $(INST_HEADERS) | build
	$(CC) -c -o $@ $<
build/ainsert.bin: build/ainsert.o
	objcopy -O binary -j .text $< $@
build/ainstall.o: src/ainstall.S build/ainsert.bin build/atypes.bin build/acheck.bin
	$(CC) -c -o $@ $<
build/ainstall.bin: build/ainstall.o
	objcopy -O binary -j .text $< $@

build/bijlookup.o: src/opfresh.S | build
	$(CC) -DHT_BIJ_LOOKUP -c -o $@ $<
build/bijlookup.bin: build/bijlookup.o
	objcopy -O binary -j .text $< $@

build/bijuse.o: src/bijuse.S src/typed.h src/opaque.h $(INST_HEADERS) build/rawscheme.bin build/bijlookup.bin
	$(CC) -c -o $@ $<
build/bijuse.bin: build/bijuse.o
	objcopy -O binary -j .text $< $@
build/bijuse.so: tests/bijuse.S build/bijuse.bin
	$(CC) -shared -nostdlib -o $@ $<

build/bijapp.o: src/bijapp.S src/typed.h src/opaque.h $(INST_HEADERS) build/rawdefhead.bin
	$(CC) -c -o $@ $<
build/bijapp.bin: build/bijapp.o
	objcopy -O binary -j .text $< $@
build/bijapp.so: tests/bijapp.S build/bijapp.bin
	$(CC) -shared -nostdlib -o $@ $<

build/bijcore.o: src/bijcore.S src/typed.h src/opaque.h $(INST_HEADERS) build/bijapp.bin
	$(CC) -c -o $@ $<
build/bijcore.bin: build/bijcore.o
	objcopy -O binary -j .text $< $@
build/bijcore.so: tests/bijcore.S build/bijcore.bin
	$(CC) -shared -nostdlib -o $@ $<

build/bijlaw.o: src/bijlaw.S build/rawequation.bin build/bijcore.bin
	$(CC) -c -o $@ $<
build/bijlaw.bin: build/bijlaw.o
	objcopy -O binary -j .text $< $@
build/bijlaw.so: tests/bijlaw.S build/bijlaw.bin
	$(CC) -shared -nostdlib -o $@ $<

build/bijclaim.o: src/bijclaim.S src/typed.h src/opaque.h $(INST_HEADERS) build/rawequation.bin build/bijlaw.bin
	$(CC) -c -o $@ $<
build/bijclaim.bin: build/bijclaim.o
	objcopy -O binary -j .text $< $@
build/bijclaim.so: tests/bijclaim.S build/bijclaim.bin
	$(CC) -shared -nostdlib -o $@ $<

build/dread.o: src/dread.S src/typed.h src/opaque.h $(INST_HEADERS) build/indexcode.bin
	$(CC) -c -o $@ $<
build/dread.bin: build/dread.o
	objcopy -O binary -j .text $< $@
build/dread.so: tests/dread.S build/dread.bin src/classes.S build/digits.bin build/short.bin
	$(CC) -shared -nostdlib -o $@ $< src/classes.S

build/bijselect.o: src/bijselect.S src/typed.h src/opaque.h $(INST_HEADERS) build/bijclaim.bin
	$(CC) -c -o $@ $<
build/bijselect.bin: build/bijselect.o
	objcopy -O binary -j .text $< $@
build/bijselect.so: tests/bijselect.S build/bijselect.bin
	$(CC) -shared -nostdlib -o $@ $<

build/fact.o: src/fact.S src/fact.inc src/opaque.h $(INST_HEADERS) | build
	$(CC) -c -o $@ $<
build/fact.bin: build/fact.o
	objcopy -O binary -j .text $< $@

build/bijpublish.o: src/bijpublish.S build/fact.bin build/bijselect.bin
	$(CC) -c -o $@ $<
build/bijpublish.bin: build/bijpublish.o
	objcopy -O binary -j .text $< $@
build/bijpublish.so: tests/bijpublish.S build/bijpublish.bin
	$(CC) -shared -nostdlib -o $@ $<

build/bijtheorem.o: src/bijtheorem.S src/typed.h src/opaque.h $(INST_HEADERS) build/slotcode.bin build/bijpublish.bin
	$(CC) -c -o $@ $<
build/bijtheorem.bin: build/bijtheorem.o
	objcopy -O binary -j .text $< $@
build/bijtheorem.so: tests/bijtheorem.S build/bijtheorem.bin
	$(CC) -shared -nostdlib -o $@ $<

build/typeddrive.o: src/drive.S build/headercode.bin build/recordcode.bin
	$(CC) -DHT_OPAQUE -DHT_TYPED_DRIVER -c -o $@ $<
build/rawtypeddrive.bin: build/typeddrive.o
	objcopy -O binary -j .text $< $@
build/typedgate.o: src/typedgate.S src/typed.h src/opaque.h $(INST_HEADERS) build/bijuse.bin build/bfull.bin build/ainstall.bin build/dread.bin build/bijtheorem.bin
	$(CC) -c -o $@ $<
build/typedgate.bin: build/typedgate.o
	objcopy -O binary -j .text $< $@
build/anchor.o: src/anchor.S src/typed.h src/opaque.h $(INST_HEADERS) | build
	$(CC) -c -o $@ $<
build/anchor.bin: build/anchor.o
	objcopy -O binary -j .text $< $@
build/anchors.h: tests/anchors.tokens scripts/pins.py | build
	python3 scripts/pins.py $< $@ --anchors
build/typed-goals.h: tests/typed.tokens scripts/pins.py | build
	python3 scripts/pins.py $< $@ --typed
TYPED_PARTS = $(subst build/rawopaquedrive.bin,build/rawtypeddrive.bin,$(OPAQUE_PARTS)) build/typedgate.bin build/anchor.bin
build/typed: src/typed_launch.c src/typed.h src/inference.S src/classes.S src/opaque.h src/exports.h $(INST_HEADERS) $(TYPED_PARTS) build/digits.bin build/short.bin build/typed-goals.h build/anchors.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -o $@ src/typed_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cat $(TYPED_PARTS) | cmp - $@.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cat build/digits.bin build/short.bin | cmp - $@.classes

.PHONY: test-typed typed-benchmark
test-typed: build/typed
	python3 tests/typed.py --prime
typed-benchmark: test-typed build/measure
	python3 benchmark/typed.py >build/typed-prime.json

build/typed-profile: build/typed benchmark/typed-sample.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_SAMPLE -D_GNU_SOURCE -Ibenchmark -o $@ src/typed_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cmp build/typed.bin $@.bin
	printf '%s\n' $(TYPED_PARTS) >build/typed-parts.txt
.PHONY: profile-typed
PROFILE_MIB ?= 64
profile-typed: build/typed-profile
	python3 benchmark/typed-profile.py build/fermat-pruned.50 $(PROFILE_MIB) >build/typed-profile.json

.PHONY: test-typed-case
build/typed-case: benchmark/typed-case.cpp tests/tmatch.S src/project.h src/layout.h build/rawtmatch.bin build/project.o
	$(CXX) -O3 -Wall -Wextra -Werror -std=c++17 -o $@ benchmark/typed-case.cpp tests/tmatch.S build/project.o
test-typed-case: build/typed-case
	echo '6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36  build/fermat-pruned.50' | sha256sum -c
	build/typed-case build/fermat-pruned.50

.PHONY: typed-wide prove-wide
typed-wide:
	python3 scripts/wide.py
prove-wide:
	python3 scripts/wide.py --prove

.PHONY: run-typed-pruned bench-typed-pruned
run-typed-pruned: typed-wide
	taskset -c $${CPU:-17} build/typed-wide fermat build/fermat-pruned.50
bench-typed-pruned: typed-wide build/measure
	CPU=$${CPU:-17} python3 benchmark/run.py --typed build/typed-wide build/fermat-pruned.50 >build/typed-pruned.json

.PHONY: test-anchors
test-anchors: build/typed
	python3 tests/anchors.py

.PHONY: profile-typed-wide
profile-typed-wide:
	CPU=$${CPU:-17} python3 scripts/wide.py --profile

build/filter.o: src/filter.S | build
	$(CC) -c -o $@ $<
build/filter.bin: build/filter.o
	objcopy -O binary -j .text $< $@
build/filter-test: tests/filter.c build/filter.o
	$(CC) $(CFLAGS) -o $@ $^
.PHONY: test-filter typed-filter bench-filter
test-filter: build/filter-test
	build/filter-test

# Experimental replacement of the 18 chain probes in an isolated wide build.
build/try-filter: build/typed build/filter.bin scripts/filter.py
	python3 scripts/filter.py prepare
	$(CC) $(CFLAGS) -Ibuild -Isrc $(filter-out -Ibuild,$(OPAQUE_CFLAGS)) -DHT_TYPED_DRIVER -DHT_WIDE -o $@ build/try-launch.c build/try-wrapper.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	objcopy -O binary -j .ht_classes $@ $@.classes
	cmp build/typed.classes $@.classes
	python3 scripts/filter.py check
typed-filter: test-filter
	python3 scripts/wide.py --filter
bench-filter: typed-filter build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py build/holtrace-20261122/holtrace-verify build/typed-filter build/fermat-pruned.50 >build/paired-filter.json

.PHONY: prove-typed
prove-typed:
	python3 scripts/wide.py --compose

build/multi-goal.h: tests/multi.tokens scripts/multi-goal.py scripts/goal.py scripts/pins.py | build
	python3 scripts/multi-goal.py >$@.tmp
	python3 -c 'assert open("$@.tmp").read().split("{")[1].split("}")[0].split(",") == open("$<").read().split()'
	mv $@.tmp $@
build/typed-multi: build/typed build/multi-goal.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_MULTI -o $@ src/typed_launch.c src/inference.S src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin
	cmp build/typed.bin $@.bin

.PHONY: test-typed-multi bench-paired-wide
test-typed-multi: build/measure
	python3 scripts/wide.py --multi
	echo '7d5960716543bdd12c7e2aaddbf97073527f657e8c5f9527a796b6dafc3a8710  build/multi.50' | sha256sum -c -
	HT_STATS=1 taskset -c $${CPU:-17} build/measure build/typed-multi --latency multi build/multi.50

bench-paired-wide: typed-wide build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py build/holtrace-20261122/holtrace-verify build/typed-wide build/fermat-pruned.50 >build/paired-wide.json

.PHONY: bench-triples
bench-triples: typed-wide typed-filter build/measure
	CPU=$${CPU:-17} python3 benchmark/triples.py build/holtrace-20261122/holtrace-verify build/typed-wide build/typed-filter build/fermat-pruned.50 >build/triples.json

.PHONY: test-typed-entry
test-typed-entry: typed-wide
	taskset -c $${CPU:-17} python3 tests/entry.py build/typed-wide build/fermat-pruned.50

.PHONY: typed-compact prove-compact
typed-compact:
	python3 scripts/wide.py --compact
prove-compact:
	python3 scripts/wide.py --compact --compose

build/sequents: benchmark/poly.hpp benchmark/instances.hpp benchmark/subsume.hpp benchmark/footprint.hpp benchmark/implicit.hpp
build/align build/depth build/sequents build/blocks: benchmark/tracefile.hpp
build/align build/depth build/shorten build/sequents build/redirect build/blocks: build/%: benchmark/%.cpp benchmark/wire.hpp | build
	$(CXX) $(CFLAGS) -std=c++17 -o $@ $<
build/live: benchmark/live.cpp benchmark/wire.hpp | build
	$(CXX) $(CFLAGS) -std=c++17 -o $@ $<

.PHONY: test-live live-pruned live-joined run-typed-joined bench-typed-joined
test-live: build/live
	python3 tests/live.py
live-pruned: test-live
	taskset -c $${CPU:-17} python3 benchmark/live.py pruned >build/live-pruned.json
live-joined: test-live
	taskset -c $${CPU:-17} python3 benchmark/live.py joined >build/live-joined.json
run-typed-joined: typed-wide
	taskset -c $${CPU:-17} build/typed-wide fermat build/joined.50
bench-typed-joined: typed-wide build/measure
	CPU=$${CPU:-17} python3 benchmark/run.py --typed build/typed-wide build/joined.50 >build/typed-joined.json

.PHONY: test-compact test-compact-entry
build/compact-test: tests/compact.c src/compact.S | build
	$(CC) $(CFLAGS) -o $@ $^
test-compact: build/compact-test
	build/compact-test
test-compact-entry: typed-compact test-compact
	taskset -c $${CPU:-17} python3 tests/entry.py --compact build/typed-compact build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-compact

.PHONY: typed-wide-thp typed-compact-thp
typed-wide-thp: typed-wide
	python3 scripts/wide.py --thp
	cmp build/typed-wide.bin build/typed-wide-thp.bin
	cmp build/typed-wide.classes build/typed-wide-thp.classes
typed-compact-thp: typed-compact
	python3 scripts/wide.py --compact --thp
	cmp build/typed-compact.bin build/typed-compact-thp.bin
	cmp build/typed-compact.classes build/typed-compact-thp.classes

.PHONY: test-thp-entry bench-thp
test-thp-entry: typed-wide-thp typed-compact-thp
	taskset -c $${CPU:-17} python3 tests/entry.py build/typed-wide-thp build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/entry.py --compact build/typed-compact-thp build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-wide-thp
	taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-compact-thp
bench-thp: typed-wide-thp typed-compact-thp build/measure
	CPU=$${CPU:-17} python3 benchmark/triples.py build/holtrace-20261122/holtrace-verify build/typed-wide-thp build/typed-compact-thp build/fermat-pruned.50 >build/thp-triples.json

.PHONY: test-counters
build/counters: benchmark/counters.c | build
	$(CC) $(CFLAGS) -o $@ $<
test-counters: build/counters
	python3 tests/counters.py

.PHONY: reuse-probe
reuse-probe: typed-wide build/bindcode.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h
	python3 benchmark/reuse.py
	$(CC) $(CFLAGS) -mgeneral-regs-only -Isrc -Ibenchmark $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -o build/reuse build/reuse.c build/reuse.S src/classes.S

build/pruned.slots: build/live build/fermat-pruned.50
	taskset -c $${CPU:-17} build/live build/fermat-pruned.50 $@.tmp >build/reuse.json
	mv $@.tmp $@

.PHONY: bench-reuse
bench-reuse: reuse-probe build/counters build/pruned.slots
	CPU=$${CPU:-17} python3 benchmark/reuse-run.py >build/reuse-results.json

.PHONY: test-library-entry
test-library-entry: typed-wide
	python3 scripts/wide.py --multi
	cmp build/typed-wide.bin build/typed-multi.bin
	taskset -c $${CPU:-17} python3 tests/entry.py --target prime build/typed-wide build/prime.50
	taskset -c $${CPU:-17} python3 tests/entry.py --target multi build/typed-multi build/multi.50

build/startup.o: src/startup.S | build
	$(CC) -c -o $@ $<
build/startup.bin: build/startup.o
	objcopy -O binary -j .text $< $@
	test "$$(wc -c <$@)" = 125
.PHONY: typed-start test-start link-start
typed-start: typed-compact
	$(MAKE) link-start
link-start: build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_THP -o build/typed-start src/typed_launch.c src/startcall.S
	objcopy -O binary -j .ht_start build/typed-start build/typed-start.image
	{ cat build/digits.bin build/short.bin && printf ind && cat build/startup.bin build/typed-compact.bin; } | cmp - build/typed-start.image
	tail -c +641 build/typed-start.image >build/typed-start.bin
	cmp build/typed-compact.bin build/typed-start.bin
test-start: typed-start
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-start build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-start

.PHONY: reference-thp bench-start-hints
reference-thp: | build
	python3 benchmark/reference-thp.py
bench-start-hints: typed-start reference-thp build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --hint-c build/reference-thp/holtrace-verify build/typed-start build/fermat-pruned.50 >build/paired-hints.json

.PHONY: origin-probe test-origin test-origin-fermat bench-origin
origin-probe: | build
	taskset -c $${CPU:-17} python3 benchmark/direct.py
test-origin: origin-probe
	taskset -c $${CPU:-17} python3 tests/origins.py
test-origin-fermat: test-origin
	taskset -c $${CPU:-17} python3 tests/origins.py --fermat
bench-origin: test-origin-fermat build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --origin build/origin-control build/origin-direct build/fermat-pruned.50 >build/paired-origin.json

.PHONY: reference-reserve bench-all-hints
reference-reserve: | build
	python3 benchmark/reference-thp.py --reserve
bench-all-hints: typed-start reference-thp reference-reserve build/measure
	CPU=$${CPU:-17} python3 benchmark/triples.py build/reference-thp/holtrace-verify build/reference-reserve/holtrace-verify build/typed-start build/fermat-pruned.50 >build/all-hints.json

.PHONY: test-forms test-cosim
test-forms: typed-start
	python3 tests/forms.py | cmp - tests/forms.md
test-cosim: test-forms
	tests/cosim.sh

.PHONY: test-mask-origin test-mask-fermat bench-mask
test-mask-origin: | build
	taskset -c $${CPU:-17} python3 benchmark/direct.py --mask
	taskset -c $${CPU:-17} python3 tests/origins.py --mask
test-mask-fermat: test-mask-origin
	taskset -c $${CPU:-17} python3 tests/origins.py --mask --fermat
bench-mask: test-mask-fermat build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --origin build/mask-control build/mask-direct build/fermat-pruned.50 >build/paired-mask.json

.PHONY: bench-base typed-start-base link-start-base
typed-start-base: typed-start
	$(MAKE) link-start-base
link-start-base: build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -o build/typed-start-base src/typed_launch.c src/startcall.S
	objcopy -O binary -j .ht_start build/typed-start-base build/typed-start-base.image
	cmp build/typed-start.image build/typed-start-base.image
bench-base: typed-start-base build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --base build/holtrace-20261122/holtrace-verify build/typed-start-base build/fermat-pruned.50 >build/paired-base.json

.PHONY: reference-snapshot bench-snapshot
reference-snapshot: | build
	python3 benchmark/reference-thp.py --snapshot
bench-snapshot: typed-start reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot build/reference-snapshot/holtrace-verify build/typed-start build/fermat-pruned.50 >build/paired-snapshot.json

.PHONY: test-pages
test-pages:
	python3 benchmark/page_report.py --archive | cmp - benchmark/PAGES.md

.PHONY: typed-mask prove-mask test-mask-start
typed-mask:
	python3 scripts/wide.py --compact --mask
prove-mask:
	python3 scripts/wide.py --compact --mask --compose
test-mask-start: typed-mask
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-mask-start build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-mask-start

.PHONY: test-mask-forms test-mask-cosim
test-mask-forms: typed-mask
	python3 tests/forms.py --mask | cmp - tests/forms-mask.md
test-mask-cosim: test-mask-forms
	tests/cosim.sh --mask

.PHONY: bench-mask-snapshot test-locality bench-locality bench-locality-full
bench-mask-snapshot: typed-mask reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot build/reference-snapshot/holtrace-verify build/typed-mask-start build/fermat-pruned.50 >build/paired-mask-snapshot.json
test-locality: typed-mask build/measure
	taskset -c $${CPU:-17} python3 benchmark/locality.py
	taskset -c $${CPU:-17} python3 benchmark/prefix.py 128 build/anchor-128.50
	taskset -c $${CPU:-17} build/holtrace-20261122/holtrace-verify <build/anchor-128.50
bench-locality: test-locality
	CPU=$${CPU:-17} python3 benchmark/local-run.py >build/local-prefix.json
bench-locality-full: test-locality
	CPU=$${CPU:-17} python3 benchmark/local-run.py --full >build/local-full.json

build/near.o: src/compact.S | build
	$(CC) -DHT_NEAR_HASH -c -o $@ $<
build/near.bin: build/near.o
	objcopy -O binary -j .text $< $@

.PHONY: test-near
build/near-test: tests/compact.c build/near.o
	$(CC) $(CFLAGS) -DHT_NEAR_HASH -o $@ $^
test-near: build/near-test build/near.bin build/compact-test
	test $$(wc -c <build/near.bin) = 115
	build/near-test
	build/compact-test

.PHONY: typed-near prove-near test-near-start
typed-near:
	python3 scripts/wide.py --compact --mask --near
prove-near:
	python3 scripts/wide.py --compact --mask --near --compose
test-near-start: typed-near
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-near-start build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-near-start

.PHONY: bench-near-snapshot
bench-near-snapshot: typed-near reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot build/reference-snapshot/holtrace-verify build/typed-near-start build/fermat-pruned.50 >build/paired-near-snapshot.json

.PHONY: test-near-forms test-near-cosim
test-near-forms: typed-near
	python3 tests/forms.py --near | cmp - tests/forms-near.md
test-near-cosim: test-near-forms
	tests/cosim.sh --near

.PHONY: test-imports
test-imports: | build
	python3 tests/imports.py

.PHONY: typed-library link-library test-library-start bench-library
typed-library: typed-start
	$(MAKE) link-library
link-library: build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h build/multi-goal.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_MULTI -o build/typed-library src/typed_launch.c src/startcall.S
	objcopy -O binary -j .ht_start build/typed-library build/typed-library.image
	cmp build/typed-start.image build/typed-library.image
	tail -c +641 build/typed-library.image >build/typed-library.bin
	cmp build/typed-compact.bin build/typed-library.bin
test-library-start: typed-library
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup --target prime build/typed-library build/prime.50
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup --target multi build/typed-library build/multi.50
bench-library: test-library-start build/measure
	for job in prime multi; do \
		CPU=$${CPU:-17} python3 benchmark/paired.py --library $$job build/holtrace-20261122/holtrace-verify build/typed-library build/$$job.50 > build/paired-library-$$job.json || exit 1; \
	done

.PHONY: bench-near-base test-near-base
test-near-base: typed-near
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-near-base build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-near-base
bench-near-base: typed-near build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --base build/holtrace-20261122/holtrace-verify build/typed-near-base build/fermat-pruned.50 >build/paired-near-base.json

.PHONY: profile-near link-near-profile
profile-near:
	CPU=$${CPU:-17} python3 scripts/wide.py --compact --mask --near --profile
link-near-profile:
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_THP -DHT_NEAR_PROFILE -DHT_SAMPLE -D_GNU_SOURCE -Ibenchmark -o build/typed-profile src/typed_launch.c src/startcall.S
	objcopy -O binary -j .ht_start build/typed-profile build/typed-profile.image
	cmp build/typed-start.image build/typed-profile.image
	tail -c +641 build/typed-profile.image >build/typed-profile.bin
	printf '%s\n' $(TYPED_PARTS) >build/typed-parts.txt

.PHONY: test-frame bench-frame bench-frame-full frame-build
build/frame-byte.o: src/frame.S | build
	$(CC) -c -o $@ $<
build/frame-quad.o: src/frame.S | build
	$(CC) -c -DHT_QUAD -o $@ $<
build/frame-%.bin: build/frame-%.o
	objcopy -O binary -j .text $< $@
build/frame-%-test: tests/line.c tests/line.S build/line.o build/header.o build/frame-%.o
	$(CC) $(CFLAGS) -o $@ $^
frame-build: build/recordcode.bin build/frame-byte.bin build/frame-quad.bin build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h
	python3 benchmark/frame.py
test-frame: typed-near build/frame-byte-test build/frame-quad-test build/measure
	for mode in byte quad; do \
		build/frame-$$mode-test && build/frame-$$mode-test build/prime.50 || exit 1; \
	done
	$(MAKE) frame-build
bench-frame: test-frame
	taskset -c $${CPU:-17} python3 benchmark/prefix.py 128 build/anchor-128.50
	CPU=$${CPU:-17} python3 benchmark/local-run.py --frame >build/frame-prefix.json
bench-frame-full: test-frame
	CPU=$${CPU:-17} python3 benchmark/local-run.py --frame --full >build/frame-full.json

.PHONY: typed-frame prove-frame test-frame-start
typed-frame:
	python3 scripts/wide.py --compact --mask --near --frame
prove-frame:
	python3 scripts/wide.py --compact --mask --near --frame --compose
test-frame-start: typed-frame
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-frame-start build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-frame-start

.PHONY: test-frame-forms test-frame-cosim
test-frame-forms: typed-frame
	python3 tests/forms.py --frame | cmp - tests/forms-frame.md
test-frame-cosim: test-frame-forms
	tests/cosim.sh --frame

.PHONY: bench-shortcut
bench-shortcut: typed-near build/recordcode.bin build/frame-byte.bin build/frame-quad.bin build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h build/measure
	taskset -c $${CPU:-17} python3 benchmark/frame.py --shortcut
	taskset -c $${CPU:-17} python3 benchmark/prefix.py 128 build/anchor-128.50
	CPU=$${CPU:-17} python3 benchmark/local-run.py --shortcut >build/shortcut-prefix.json

.PHONY: link-hint-scan test-scan-start
link-hint-scan: build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -DHT_THP -o build/scan-start src/typed_launch.c src/startcall.S
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -o build/scan-base src/typed_launch.c src/startcall.S
	for mode in start base; do \
		objcopy -O binary -j .ht_start build/scan-$$mode build/scan-$$mode.image && \
		cmp build/typed-start.image build/scan-$$mode.image || exit 1; \
	done
test-scan-start: typed-frame build/hint-scan-test
	build/hint-scan-test
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-scan-start build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-scan-start
	taskset -c $${CPU:-17} build/typed-scan-base prime build/prime.50
build/hint-scan-test: tests/hint_scan.c src/hint_scan.h | build
	$(CC) $(CFLAGS) -Isrc -o $@ $<

.PHONY: bench-hint-scan bench-scan-snapshot bench-scan-base test-scan-base
bench-hint-scan: build/hint-scan-test
	CPU=$${CPU:-18} python3 benchmark/hint_run.py >build/hint-scan.json
bench-scan-snapshot: typed-frame reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot build/reference-snapshot/holtrace-verify build/typed-scan-start build/fermat-pruned.50 >build/paired-scan-snapshot.json
bench-scan-base: typed-frame build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --base build/holtrace-20261122/holtrace-verify build/typed-scan-base build/fermat-pruned.50 >build/paired-scan-base.json
test-scan-base: typed-frame
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-scan-base build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-scan-base

.PHONY: bench-late
bench-late: typed-near build/recordcode.bin build/frame-byte.bin build/frame-quad.bin build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h build/measure
	taskset -c $${CPU:-17} python3 benchmark/frame.py --late
	taskset -c $${CPU:-17} python3 benchmark/prefix.py 128 build/anchor-128.50
	CPU=$${CPU:-17} python3 benchmark/local-run.py --late >build/late-prefix.json

build/late.o: src/late.S src/opaque.h | build
	$(CC) -c -o $@ $<
build/late.bin: build/late.o
	objcopy -O binary -j .text $< $@
	test "$$(stat -c %s $@)" = 38

.PHONY: typed-late prove-late test-late-start
typed-late:
	python3 scripts/wide.py --compact --mask --near --frame --late
prove-late:
	python3 scripts/wide.py --compact --mask --near --frame --late --compose
test-late-start: typed-late
	for mode in start base; do \
		taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-late-$$mode build/fermat-pruned.50 && \
		taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-late-$$mode && \
		taskset -c $${CPU:-17} build/typed-late-$$mode prime build/prime.50 || exit 1; \
	done

.PHONY: test-late-forms test-late-cosim
test-late-forms: typed-late
	python3 tests/forms.py --late | cmp - tests/forms-late.md
test-late-cosim: test-late-forms
	tests/cosim.sh --late

.PHONY: bench-late-snapshot bench-late-base
bench-late-snapshot: typed-late reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot build/reference-snapshot/holtrace-verify build/typed-late-start build/fermat-pruned.50 >build/paired-late-snapshot.json
bench-late-base: typed-late build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --base build/holtrace-20261122/holtrace-verify build/typed-late-base build/fermat-pruned.50 >build/paired-late-base.json

.PHONY: link-bucket bench-buckets
link-bucket:
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -DHT_THP -o $(PROBE_OUT) src/typed_launch.c $(PROBE_FILE)
	objcopy -O binary -j .ht_start $(PROBE_OUT) $(PROBE_OUT).image
.PHONY: test-fused bench-fused
test-fused: checker build/near.bin build/appcode.bin build/fast_args.bin build/operand.bin
	taskset -c $${CPU:-16} python3 benchmark/fused.py
bench-fused: test-fused build/measure
	taskset -c $${CPU:-16} python3 benchmark/prefix.py 128 build/anchor-128.50
	CPU=$${CPU:-16} python3 benchmark/local-run.py --fused >build/fused.json
bench-buckets: typed-late build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h build/measure
	taskset -c $${CPU:-18} python3 benchmark/buckets.py
	taskset -c $${CPU:-18} python3 benchmark/prefix.py 128 build/anchor-128.50
	CPU=$${CPU:-18} python3 benchmark/local-run.py --atom >build/bucket-atom.json
	CPU=$${CPU:-18} python3 benchmark/local-run.py --offset >build/bucket-offset.json
	CPU=$${CPU:-18} python3 benchmark/local-run.py --narrow >build/bucket-narrow.json

.PHONY: typed-adapt test-adapt bench-adapt
typed-adapt: typed-near build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h build/multi-goal.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -DHT_ADAPT -DHT_MULTI -DHT_START_CORE='"build/typed-near-start.bin"' -o build/typed-adapt src/typed_launch.c src/startcall.S
	objcopy -O binary -j .ht_start build/typed-adapt build/typed-adapt.image
	cmp build/typed-near-start.image build/typed-adapt.image
	tail -c +641 build/typed-adapt.image >build/typed-adapt.bin
	cmp build/typed-near-start.bin build/typed-adapt.bin
test-adapt: typed-adapt
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup --target prime build/typed-adapt build/prime.50
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup --target multi build/typed-adapt build/multi.50
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-adapt build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-adapt
bench-adapt: test-adapt build/measure
	for job in prime multi; do \
		CPU=$${CPU:-17} python3 benchmark/paired.py --library $$job build/holtrace-20261122/holtrace-verify build/typed-adapt build/$$job.50 > build/paired-adapt-$$job.json || exit 1; \
	done

.PHONY: test-linked
test-linked: typed-near typed-frame typed-late typed-refs typed-marker typed-quartet checker
	taskset -c $${CPU:-17} python3 tests/linked.py

# Use stdin so a local symlink to a trace works as well as a regular file.
build/prime.50.zst build/fermat-pruned.50.zst: build/%.50.zst: build/%.50
	taskset -c $${CPU:-17} zstd --single-thread --no-asyncio -3 -c <$< >$@.tmp
	mv $@.tmp $@
.PHONY: test-ingest bench-storage bench-zstd
test-ingest: checker build/measure build/prime.50.zst
	CPU=$${CPU:-17} python3 benchmark/ingest.py plain --prime >build/test-ingest-plain.json
	CPU=$${CPU:-17} python3 benchmark/ingest.py zstd --prime >build/test-ingest-zstd.json
bench-storage: checker build/measure
	CPU=$${CPU:-17} python3 benchmark/ingest.py plain >build/paired-storage.json
bench-zstd: checker build/measure build/fermat-pruned.50.zst
	CPU=$${CPU:-17} python3 benchmark/ingest.py zstd >build/paired-zstd.json

build/quick-%.o: benchmark/quick.S | build
	$(CC) -c -DHT_QUICK=$* -o $@ $<
build/quick-%.bin: build/quick-%.o
	objcopy -O binary -j .text $< $@
build/quick-%-test: tests/index.c tests/pair.S build/trio.o build/quick-%.o build/sequence.so build/slot.so build/duo.so build/fetch.so build/pair.so build/args.so build/fun.so build/tycon.so
	$(CC) $(CFLAGS) -o $@ tests/index.c tests/pair.S build/trio.o build/quick-$*.o -Lbuild -l:sequence.so -l:slot.so -l:duo.so -l:fetch.so -l:pair.so -l:args.so -l:fun.so -l:tycon.so -Wl,-rpath,'$$ORIGIN'
.PHONY: bench-quick
bench-quick: typed-late build/indexcode.bin build/quick-1.bin build/quick-2.bin build/quick-3.bin build/quick-1-test build/quick-2-test build/quick-3-test build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h build/measure
	taskset -c $${CPU:-18} python3 benchmark/quick.py
	taskset -c $${CPU:-18} python3 benchmark/prefix.py 128 build/anchor-128.50
	CPU=$${CPU:-18} python3 benchmark/local-run.py --quick >build/quick.json

build/refs-%.o: benchmark/refs.S | build
	$(CC) -c -DHT_REFS=$* -o $@ $<
build/refs-%.bin: build/refs-%.o
	objcopy -O binary -j .text $< $@
build/refs-%-test: tests/index.c tests/pair.S build/trio.o build/index.o build/refs-%.o build/sequence.so build/slot.so build/duo.so build/fetch.so build/pair.so build/args.so build/fun.so build/tycon.so
	$(CC) $(CFLAGS) -o $@ tests/index.c tests/pair.S build/trio.o build/index.o build/refs-$*.o -Lbuild -l:sequence.so -l:slot.so -l:duo.so -l:fetch.so -l:pair.so -l:args.so -l:fun.so -l:tycon.so -Wl,-rpath,'$$ORIGIN'
.PHONY: bench-refs
bench-refs: typed-late build/argscode.bin build/refs-0.bin build/refs-0-test build/refs-1.bin build/refs-2.bin build/refs-3.bin build/refs-1-test build/refs-2-test build/refs-3-test build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h build/measure
	taskset -c $${CPU:-18} python3 benchmark/quick.py --refs
	taskset -c $${CPU:-18} python3 benchmark/prefix.py 128 build/anchor-128.50
	CPU=$${CPU:-18} python3 benchmark/local-run.py --refs >build/refs.json

build/operand.o: src/operand.S | build
	$(CC) -c -o $@ $<
build/operand.bin: build/operand.o
	objcopy -O binary -j .text $< $@
	test "$$(stat -c %s $@)" = 200
build/fast_args.o: src/fast_args.S build/operand.bin
	$(CC) -c -o $@ $<
build/fast_args.bin: build/fast_args.o
	objcopy -O binary -j .text $< $@
	test "$$(stat -c %s $@)" = 419
.PHONY: test-fast-args
test-fast-args: build/fast_args.bin build/refs-0.bin build/refs-0-test
	cmp build/fast_args.bin build/refs-0.bin
	build/refs-0-test

.PHONY: typed-refs prove-refs test-refs-start
typed-refs:
	python3 scripts/wide.py --compact --mask --near --frame --late --refs
prove-refs:
	python3 scripts/wide.py --compact --mask --near --frame --late --refs --compose
test-refs-start: typed-refs test-fast-args
	for mode in start base; do \
		taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-refs-$$mode build/fermat-pruned.50 && \
		taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-refs-$$mode && \
		taskset -c $${CPU:-17} build/typed-refs-$$mode prime build/prime.50 || exit 1; \
	done

.PHONY: test-refs-forms test-refs-cosim
test-refs-forms: typed-refs
	python3 tests/forms.py --refs | cmp - tests/forms-refs.md
test-refs-cosim: test-refs-forms
	tests/cosim.sh --refs

.PHONY: bench-refs-snapshot bench-refs-base
bench-refs-snapshot: typed-refs reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot build/reference-snapshot/holtrace-verify build/typed-refs-start build/fermat-pruned.50 >build/paired-refs-snapshot.json
bench-refs-base: typed-refs build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --base build/holtrace-20261122/holtrace-verify build/typed-refs-base build/fermat-pruned.50 >build/paired-refs-base.json

.PHONY: profile-refs
profile-refs:
	CPU=$${CPU:-17} python3 scripts/wide.py --compact --mask --near --frame --late --refs --profile

.PHONY: bench-marker
bench-marker: typed-refs build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h build/measure
	taskset -c $${CPU:-18} python3 benchmark/marker.py
	taskset -c $${CPU:-18} python3 benchmark/prefix.py 128 build/anchor-128.50
	CPU=$${CPU:-18} python3 benchmark/local-run.py --marker >build/marker.json
	taskset -c $${CPU:-18} python3 benchmark/prefix.py 512 build/anchor-512.50
	CPU=$${CPU:-18} python3 benchmark/local-run.py --marker --long >build/marker-long.json

.PHONY: typed-marker prove-marker test-marker-start
typed-marker:
	python3 scripts/wide.py --compact --mask --near --frame --late --refs --marker
prove-marker:
	python3 scripts/wide.py --compact --mask --near --frame --late --refs --marker --compose
test-marker-start: typed-marker test-fast-args
	for mode in start base; do \
		taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-marker-$$mode build/fermat-pruned.50 && \
		taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-marker-$$mode && \
		taskset -c $${CPU:-17} build/typed-marker-$$mode prime build/prime.50 || exit 1; \
	done

.PHONY: test-marker-forms test-marker-cosim
test-marker-forms: typed-marker
	python3 tests/forms.py --marker | cmp - tests/forms-marker.md
test-marker-cosim: test-marker-forms
	tests/cosim.sh --marker

.PHONY: bench-marker-snapshot bench-marker-base
bench-marker-snapshot: typed-marker reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot build/reference-snapshot/holtrace-verify build/typed-marker-start build/fermat-pruned.50 >build/paired-marker-snapshot.json
bench-marker-base: typed-marker build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --base build/holtrace-20261122/holtrace-verify build/typed-marker-base build/fermat-pruned.50 >build/paired-marker-base.json

.PHONY: profile-marker
profile-marker:
	CPU=$${CPU:-17} python3 scripts/wide.py --compact --mask --near --frame --late --refs --marker --profile

build/octets-%.o: benchmark/octets.S | build
	$(CC) -c -DSPAN=$* -o $@ $<
build/octets-%.bin: build/octets-%.o
	objcopy -O binary -j .text $< $@
build/octets-%-test: tests/line.c tests/line.S build/line.o build/header.o build/octets-%.o
	$(CC) $(CFLAGS) -o $@ $^
.PHONY: bench-octets
bench-octets: typed-refs build/fast_args.bin build/octets-4.bin build/octets-8.bin build/octets-4-test build/octets-8-test build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h build/measure
	for span in 4 8; do build/octets-$$span-test && build/octets-$$span-test build/prime.50 || exit 1; done
	taskset -c $${CPU:-18} python3 benchmark/octets.py
	taskset -c $${CPU:-18} python3 benchmark/prefix.py 128 build/anchor-128.50
	CPU=$${CPU:-18} python3 benchmark/local-run.py --octets >build/octets.json

.PHONY: typed-quartet prove-quartet test-quartet-start
typed-quartet:
	python3 scripts/wide.py --compact --mask --near --frame --late --refs --quartet
prove-quartet:
	python3 scripts/wide.py --compact --mask --near --frame --late --refs --quartet --compose
test-quartet-start: typed-quartet build/octets-4-test
	build/octets-4-test
	build/octets-4-test build/prime.50
	for mode in start base; do \
		taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/typed-quartet-$$mode build/fermat-pruned.50 && \
		taskset -c $${CPU:-17} python3 tests/anchors.py build/typed-quartet-$$mode && \
		taskset -c $${CPU:-17} build/typed-quartet-$$mode prime build/prime.50 || exit 1; \
	done

.PHONY: test-quartet-forms test-quartet-cosim
test-quartet-forms: typed-quartet
	python3 tests/forms.py --quartet | cmp - tests/forms-quartet.md
test-quartet-cosim: test-quartet-forms
	tests/cosim.sh --quartet

.PHONY: bench-quartet-snapshot bench-quartet-base
bench-quartet-snapshot: typed-quartet reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot build/reference-snapshot/holtrace-verify build/typed-quartet-start build/fermat-pruned.50 >build/paired-quartet-snapshot.json
bench-quartet-base: typed-quartet build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --base build/holtrace-20261122/holtrace-verify build/typed-quartet-base build/fermat-pruned.50 >build/paired-quartet-base.json

.PHONY: checker prove-checker link-checker test-checker test-checker-entry test-checker-memory
checker:
	python3 scripts/wide.py --checker
prove-checker:
	python3 scripts/wide.py --checker --compose
.PHONY: prove-framer-task
prove-framer-task:
	python3 scripts/wide.py --checker --compose --framer-task
link-checker: build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h build/multi-goal.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -DHT_ADAPT -DHT_MULTI -DHT_PAGE_OPTION -o build/verified-holtrace src/typed_launch.c src/startcall.S
	objcopy -O binary -j .ht_start build/verified-holtrace build/verified-holtrace.image
	cmp build/typed-start.image build/verified-holtrace.image
	tail -c +641 build/verified-holtrace.image >build/verified-holtrace.bin
	cmp build/typed.bin build/verified-holtrace.bin
# Optional file-based task launcher. Reuse the published image verbatim.
.PHONY: task-checker task-checker-deep task-checker-large link-task-checker test-task-checker goals-checker goals-checker-deep goals-checker-long goals-checker-large test-task-limits test-goals-checker
goals-checker: checker
	$(MAKE) link-task-checker TASK_BIN=build/check TASK_SOURCE=src/check_goals.cpp
goals-checker-deep: deep-checker
	$(MAKE) link-task-checker TASK_CORE=build/checker-deep TASK_BIN=build/check-deep TASK_SOURCE=src/check_goals.cpp TASK_SHA=f07f130415120878937e38c1dde33c5f4f29f7956b6c633ca33ad3d466775b99
goals-checker-long: long-checker
	$(MAKE) link-task-checker TASK_CORE=build/checker-long TASK_BIN=build/check-long TASK_SOURCE=src/check_goals.cpp TASK_SHA=3411f9336e395fa3fcac22cf52b948648c4bdcab50029f87dd03e096ce7258e1
goals-checker-large: large-checker
	$(MAKE) link-task-checker TASK_CORE=build/checker-large TASK_BIN=build/check-large TASK_SOURCE=src/check_goals.cpp TASK_SHA=ef71d550ebcf61bcb249d5015b0b6bb0dfa4b6ce7c96dc486daa2685a866ee35
test-task-limits: goals-checker goals-checker-deep goals-checker-long
	python3 tests/task_limits.py
test-goals-checker: goals-checker
	python3 tests/goals.py
task-checker: checker
	$(MAKE) link-task-checker
task-checker-large: large-checker
	$(MAKE) link-task-checker TASK_CORE=build/checker-large TASK_BIN=build/holtrace-task-large TASK_SHA=ef71d550ebcf61bcb249d5015b0b6bb0dfa4b6ce7c96dc486daa2685a866ee35
task-checker-deep: deep-checker
	$(MAKE) link-task-checker TASK_CORE=build/checker-deep TASK_BIN=build/holtrace-task-deep TASK_SHA=f07f130415120878937e38c1dde33c5f4f29f7956b6c633ca33ad3d466775b99
TASK_CORE = build/verified-holtrace
TASK_BIN = build/holtrace-task
TASK_SOURCE = src/file_task.cpp
TASK_SHA = a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f
TASK_FRAMES = $(if $(filter build/checker-large,$(TASK_CORE)),65536,$(if $(filter build/checker-deep build/checker-long,$(TASK_CORE)),8192,1024))
TASK_LIMITS = -DHT_TASK_FRAMES=$(TASK_FRAMES) $(if $(filter build/checker-long,$(TASK_CORE)),-DHT_LONG_WALK)
link-task-checker: build/startup.bin build/digits.bin build/short.bin build/typed-goals.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -DHT_ADAPT -DHT_PAGE_OPTION -DHT_FILE_TASK -DHT_TASK_LIMITS -c src/typed_launch.c -o $(TASK_BIN)-launch.o
	$(CC) $(if $(filter build/checker-large,$(TASK_CORE)),-DHT_LARGE_STACK) -DHT_START_CORE='"$(TASK_CORE).bin"' -c src/startcall.S -o $(TASK_BIN)-call.o
	$(CXX) $(CFLAGS) -std=c++17 -DHT_TASK_LIMITS $(TASK_LIMITS) $(TASK_SOURCE) src/task_limits.cpp $(TASK_BIN)-launch.o $(TASK_BIN)-call.o -o $(TASK_BIN)
	objcopy -O binary -j .ht_start $(TASK_BIN) $(TASK_BIN).image
	cmp $(TASK_CORE).image $(TASK_BIN).image
	echo '$(TASK_SHA)  $(TASK_BIN).image' | sha256sum -c -
	cp $(TASK_CORE).bin $(TASK_BIN).bin
test-task-checker: task-checker
	python3 tests/file_task.py

.PHONY: machine-signature export-machine link-machine-task
machine-signature:
	taskset -c $${CPU:-18} scripts/machine-proof.sh signature
	python3 scripts/machine_task.py build/self/machine.raw build/self/machine
export-machine:
	taskset -c $${CPU:-19} scripts/machine-proof.sh trace

.PHONY: self-check self-check-release self-check-deep self-check-cross self-check-independent
self-check:
	scripts/self-check.sh release deep
self-check-release:
	scripts/self-check.sh release
self-check-deep:
	scripts/self-check.sh deep
self-check-independent: self-check
	scripts/replay-machine.sh machine independent --published
	scripts/replay-machine.sh machine-deep independent --published
self-check-cross: self-check
	python3 tests/machine_cross.py

.PHONY: self-task audit-machine-task
self-task:
	scripts/self-task.sh
audit-machine-task: self-task checker
	$(MAKE) link-machine-task
	python3 scripts/audit-machine.py build/self/machine --image build/self/check-machine.image

.PHONY: audit-machine-deep-task
audit-machine-deep-task: deep-checker
	scripts/self-task.sh deep
	$(MAKE) link-machine-task MACHINE_DIR=build/self-deep MACHINE_TASK=build/self-deep/machine.task MACHINE_CHECKER=build/checker-deep
	python3 scripts/audit-machine.py build/self-deep/machine --image build/self-deep/check-machine.image

MACHINE_DIR ?= build/self
MACHINE_TASK ?= build/self/machine.task
MACHINE_CHECKER ?= build/verified-holtrace
link-machine-task: build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h
	mkdir -p $(MACHINE_DIR)
	python3 scripts/machine_embed.py $(MACHINE_TASK) >$(MACHINE_DIR)/machine-vectors.h
	$(CC) $(CFLAGS) -I$(MACHINE_DIR) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -DHT_ADAPT -DHT_PAGE_OPTION -DHT_MACHINE_TASK -DHT_MACHINE_DATA='"$(MACHINE_TASK)"' -DHT_START_CORE='"$(MACHINE_CHECKER).bin"' -o $(MACHINE_DIR)/check-machine src/typed_launch.c src/startcall.S src/machine-data.S
	objcopy -O binary -j .ht_start $(MACHINE_DIR)/check-machine $(MACHINE_DIR)/check-machine.image
	cmp $(MACHINE_CHECKER).image $(MACHINE_DIR)/check-machine.image
	cp $(MACHINE_CHECKER).bin $(MACHINE_DIR)/check-machine.bin

.PHONY: link-framer-task count-proof
count-proof:
	python3 scripts/count-proof.py
.PHONY: export-frame framer-identity check-joined
check-joined: checker build/measure
	CPU=$${CPU:-13} python3 benchmark/joined-check.py >build/checker-joined.json
framer-identity:
	scripts/prove.sh framer
export-frame framer-identity frame-signature: build/frame-byte.o build/walk.o build/index.o build/scan.o build/header.o build/get.o build/put.o build/line.o build/fetch.o build/pair.o build/record.o
export-frame:
	scripts/export-frame.sh
.PHONY: frame-signature prune-pinned-frame prune-machine
frame-signature:
	taskset -c $${CPU:-18} scripts/machine-proof.sh frame-signature
	mkdir -p build/self/test-framer
	python3 scripts/machine_task.py build/self/framer.raw build/self/test-framer/task
prune-pinned-frame:
	ulimit -s 262144 && python3 scripts/machine_prune.py build/frame-identity.50 build/self/test-framer/task.json HT_FRAME_SUBROUTINE build/self/test-framer/pinned.50
prune-machine:
	ulimit -s 262144 && python3 scripts/machine_prune.py build/self/machine.50 build/self/machine.json HT_START_TASK_MACHINE build/self/machine-pruned.50
build/machine-plan: benchmark/candle/plan.cpp benchmark/tracefile.hpp benchmark/wire.hpp | build
	$(CXX) $(CFLAGS) -std=c++17 -o $@ $<
build/self/replay build/self/replay-compare &: scripts/machine-replay.sh scripts/machine_replay.ml benchmark/candle/identity.ml
	scripts/machine-replay.sh
build/framer-goal.h: build/framer.tokens scripts/pins.py
	python3 scripts/pins.py $< $@ --framer
link-framer-task: build/framer-goal.h build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -DHT_ADAPT -DHT_FRAMER_TASK -DHT_START_CORE='"build/verified-holtrace.bin"' -o build/check-framer src/typed_launch.c src/startcall.S
	objcopy -O binary -j .ht_start build/check-framer build/check-framer.image
	cmp build/verified-holtrace.image build/check-framer.image
	cp build/verified-holtrace.bin build/check-framer.bin
.PHONY: link-pruned-frame
link-pruned-frame: build/pruned-framer.tokens build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h
	mkdir -p build/pruned-include
	python3 scripts/pins.py build/pruned-framer.tokens build/pruned-include/framer-goal.h --framer
	$(CC) $(CFLAGS) -Ibuild/pruned-include $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -DHT_ADAPT -DHT_FRAMER_TASK -DHT_START_CORE='"build/verified-holtrace.bin"' -o build/check-pruned-frame src/typed_launch.c src/startcall.S
	objcopy -O binary -j .ht_start build/check-pruned-frame build/check-pruned-frame.image
	cmp build/verified-holtrace.image build/check-pruned-frame.image
	cp build/verified-holtrace.bin build/check-pruned-frame.bin
fused-checker:
	python3 scripts/wide.py --checker --fused
.PHONY: fused-checker prove-fused
prove-fused:
	python3 scripts/wide.py --checker --fused --compose
.PHONY: large-checker prove-large prove-goals-large
large-checker:
	python3 scripts/wide.py --checker --large-stack
prove-large:
	python3 scripts/wide.py --checker --large-stack --compose
prove-goals-large:
	python3 scripts/wide.py --checker --large-stack --compose --sheet

# Independent specializations never overwrite the released engines.
.PHONY: prove-goals-profile prove-variable-mask
prove-variable-mask: audit build/fast.o build/intern.o
	scripts/prove.sh variable-mask
.PHONY: prove-variable-leaf prove-work-order
build/variable_leaf.o: src/variable_leaf.S | build
	$(CC) -c $< -o $@
prove-variable-leaf: check audit build/variable_leaf.o
	scripts/prove.sh variable-leaf
prove-work-order: audit
	scripts/prove.sh work-order
FRAMES ?= 65536
VISIT_SHIFT ?= 0
LONG_WALK ?= 0
LONG_CLOSE ?= 0
LONG_DECL ?= 0
.PHONY: holtrace-goals-retry
holtrace-goals-retry: checker
	python3 scripts/intro.py
	python3 scripts/stack_profile.py 2097152 --long-walk --long-close --long-decl --retry
.PHONY: holtrace-statements test-holtrace-statements prove-holtrace-statements prove-holtrace-statements-all
holtrace-statements: checker
	python3 scripts/intro.py
	python3 scripts/stack_profile.py 2097152 --long-walk --long-close --long-decl --statements --retry
prove-holtrace-statements: checker audit
	python3 scripts/intro.py
	python3 scripts/stack_profile.py $(STATEMENT_FRAMES) --long-walk --long-close --long-decl --statements
STATEMENT_FRAMES ?= 174080
prove-holtrace-statements-all: holtrace-statements audit
	set -e; for n in $$(python3 scripts/statement_stacks.py --list); do \
	  python3 scripts/stack_profile.py $$n --long-walk --long-close --long-decl --statements; \
	done
	python3 scripts/statement_stacks.py
test-holtrace-statements: holtrace-statements
	$(MAKE) holtrace-goals
	python3 tests/statements.py --boundaries
	python3 tests/goals-entry.py --statements --coin
prove-goals-profile: checker
	@test "$(LONG_WALK)" = 0 || test "$(LONG_WALK)" = 1 || { echo 'LONG_WALK must be 0 or 1' >&2; exit 2; }
	python3 scripts/intro.py
	@test "$(LONG_CLOSE)" = 0 || test "$(LONG_CLOSE)" = 1 || { echo 'LONG_CLOSE must be 0 or 1' >&2; exit 2; }
	@test "$(LONG_DECL)" = 0 || test "$(LONG_DECL)" = 1 || { echo 'LONG_DECL must be 0 or 1' >&2; exit 2; }
	python3 scripts/stack_profile.py "$(FRAMES)" --visit-shift "$(VISIT_SHIFT)" $(if $(filter 1,$(LONG_WALK)),--long-walk) $(if $(filter 1,$(LONG_CLOSE)),--long-close) $(if $(filter 1,$(LONG_DECL)),--long-decl)

.PHONY: long-checker prove-long
long-checker:
	python3 scripts/wide.py --checker --long-walk
prove-long:
	python3 scripts/wide.py --checker --long-walk --compose

.PHONY: deep-checker prove-deep link-deep-task
deep-checker:
	python3 scripts/wide.py --checker --deep
prove-deep:
	python3 scripts/wide.py --checker --deep --compose --framer-task
link-deep-task: build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h
	mkdir -p build/deep-include
	python3 scripts/pins.py build/deep-framer.tokens build/deep-include/framer-goal.h --framer
	$(CC) $(CFLAGS) -Ibuild/deep-include $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -DHT_ADAPT -DHT_FRAMER_TASK -DHT_START_CORE='"build/checker-deep.bin"' -o build/check-framer-deep src/typed_launch.c src/startcall.S
	objcopy -O binary -j .ht_start build/check-framer-deep build/check-framer-deep.image
	cmp build/checker-deep.image build/check-framer-deep.image
	cp build/checker-deep.bin build/check-framer-deep.bin
.PHONY: replay-pruned-frame candle-framer
build/frame-laws.50: build/frame-identity.50 benchmark/prune-framer.py
	ulimit -s 262144 && taskset -c $${CPU:-11} python3 benchmark/prune-framer.py
replay-pruned-frame: link-pruned-frame link-framer-task build/depth build/measure build/frame-laws.50
	CPU=$${CPU:-11} taskset -c $${CPU:-11} python3 benchmark/pruned-frame.py >build/pruned-frame.json
	taskset -c $${CPU:-11} python3 tests/entry.py --compact --startup --pruned-frame --target framer build/check-pruned-frame build/frame-laws.50
candle-framer:
	CPU=$${CPU:-18} CANDLE_HEAP_MIB=$${CANDLE_HEAP_MIB:-11264} python3 benchmark/candle/probe.py framer >build/candle-framer.json
	cmp build/candle-framer.sexp benchmark/candle/framer.sexp
.PHONY: replay-framer test-deep
replay-framer: link-deep-task build/depth build/measure
	CPU=$${CPU:-18} python3 benchmark/framer.py >build/framer.json
	taskset -c $${CPU:-18} python3 tests/entry.py --compact --startup --deep --target framer build/check-framer-deep build/frame-identity.50
test-deep: checker deep-checker build/depth
	taskset -c $${CPU:-18} python3 tests/depth.py
	taskset -c $${CPU:-18} python3 tests/entry.py --compact --startup --deep --target prime build/checker-deep build/prime.50
.PHONY: link-archive
link-archive: build/startup.bin build/digits.bin build/short.bin build/typed-goals.h build/anchors.h build/multi-goal.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -DHT_ADAPT -DHT_MULTI -DHT_PAGE_OPTION -DHT_ARCHIVE_DUMP -DHT_START_CORE='"build/verified-holtrace.bin"' -o build/archive src/typed_launch.c src/startcall.S
	objcopy -O binary -j .ht_start build/archive build/archive.image
	cmp build/verified-holtrace.image build/archive.image
.PHONY: shortening-tools test-shortening shorten-fermat bench-shortened
shortening-tools: checker build/shorten build/sequents build/redirect
	$(MAKE) link-archive
.PHONY: reference-implicit test-implicit
reference-implicit:
	python3 benchmark/implicit-c.py
	python3 benchmark/implicit-c.py --blocks
test-implicit: build/sequents build/blocks reference-implicit
	python3 tests/implicit.py
.PHONY: test-align align-fermat separate-fermat partition-fermat bench-aligned bench-separated bench-partitioned
test-align: checker build/align
	set -o pipefail; taskset -c $${CPU:-18} python3 benchmark/align.py prime | cmp - benchmark/align-prime.json
	set -o pipefail; taskset -c $${CPU:-18} python3 benchmark/align.py prime --opaque | cmp - benchmark/separate-prime.json
	set -o pipefail; taskset -c $${CPU:-18} python3 benchmark/align.py prime --partition | cmp - benchmark/partition-prime.json
align-fermat: checker build/align
	taskset -c $${CPU:-11} python3 benchmark/align.py fermat >build/align-fermat.json
separate-fermat: checker build/align
	taskset -c $${CPU:-11} python3 benchmark/align.py fermat --opaque >build/separate-fermat.json
partition-fermat: checker build/align
	taskset -c $${CPU:-11} python3 benchmark/align.py fermat --partition >build/partition-fermat.json
.PHONY: partition-atoms-fermat bench-partition-atoms
partition-atoms-fermat: checker build/align
	taskset -c $${CPU:-14} python3 benchmark/align.py fermat --partition-atoms >build/partition-atoms-fermat.json
bench-partition-atoms: fused-checker build/measure
	CPU=$${CPU:-17} python3 benchmark/matched.py atoms-partitioned --huge-pages >build/partition-atoms-pairs.json
bench-aligned bench-separated bench-partitioned: checker build/measure
	CPU=$${CPU:-17} python3 benchmark/matched.py $(@:bench-%=%) --huge-pages >build/$(@:bench-%=%)-pairs.json
.PHONY: test-poly poly-fermat atoms-fermat data-fermat
test-poly: checker build/sequents
	taskset -c $${CPU:-18} python3 tests/poly.py
	set -o pipefail; taskset -c $${CPU:-18} env KEEP=0 python3 benchmark/poly.py prime | cmp - benchmark/poly-prime.json
	set -o pipefail; taskset -c $${CPU:-18} env KEEP=0 python3 benchmark/poly.py prime --atoms | cmp - benchmark/atoms-prime.json
	set -o pipefail; taskset -c $${CPU:-18} env KEEP=0 python3 benchmark/poly.py prime --data | cmp - benchmark/data-prime.json
data-fermat: checker build/sequents
	ulimit -s 262144 && taskset -c $${CPU:-12} python3 benchmark/poly.py fermat --data >build/data-fermat.json
atoms-fermat: checker build/sequents
	ulimit -s 262144 && taskset -c $${CPU:-12} python3 benchmark/poly.py fermat --atoms >build/atoms-fermat.json
poly-fermat: checker build/sequents
	ulimit -s 262144 && taskset -c $${CPU:-12} python3 benchmark/poly.py fermat >build/poly-fermat.json
.PHONY: test-instances instances-fermat closed-fermat lambda-fermat
test-instances: checker build/sequents
	python3 tests/instances.py
	set -o pipefail; taskset -c $${CPU:-18} env KEEP=0 python3 benchmark/instances.py prime | cmp - benchmark/instances-prime.json
	set -o pipefail; taskset -c $${CPU:-18} env KEEP=0 python3 benchmark/instances.py prime --closed | cmp - benchmark/closed-prime.json
	set -o pipefail; taskset -c $${CPU:-18} env KEEP=0 python3 benchmark/instances.py prime --lambda | cmp - benchmark/lambda-prime.json
lambda-fermat: checker build/sequents
	ulimit -s 262144 && taskset -c $${CPU:-14} python3 benchmark/instances.py fermat --lambda >build/lambda-fermat.json
closed-fermat: checker build/sequents
	ulimit -s 262144 && taskset -c $${CPU:-14} python3 benchmark/instances.py fermat --closed >build/closed-fermat.json
instances-fermat: checker build/sequents
	ulimit -s 262144 && taskset -c $${CPU:-17} python3 benchmark/instances.py fermat >build/instances-fermat.json
.PHONY: test-subsume subsume-fermat
test-subsume: checker build/sequents
	python3 tests/subsume.py
	set -o pipefail; taskset -c $${CPU:-18} env KEEP=0 python3 benchmark/subsume.py prime | cmp - benchmark/subsume-prime.json
subsume-fermat: checker build/sequents
	ulimit -s 262144 && taskset -c $${CPU:-17} python3 benchmark/subsume.py fermat >build/subsume-fermat.json
.PHONY: test-matched
test-matched:
	python3 tests/measurements.py
	python3 benchmark/matched.py --profiles benchmark
	@set -e; for results in fused-full fused-no-hints separated-pairs partitioned-pairs partition-atoms-pairs; do \
		python3 benchmark/matched.py --summary benchmark/$$results.json; \
	done
.PHONY: challenge test-challenge
test-challenge: test-splice checker build/measure
	taskset -c $${CPU:-18} python3 tests/challenge.py
challenge: test-challenge shortening-tools
	ulimit -s 262144 && CPU=$${CPU:-17} python3 benchmark/norm_proof.py $(if $(filter 1,$(FRESH)),--fresh)
.PHONY: study-producer link-producer
study-producer: shortening-tools build/retained build/join-fermat
	test -e build/flt/hol-light-trace/.ht-ready || SETUP_ONLY=1 scripts/fermat.sh
	set -o pipefail; taskset -c $${CPU:-18} python3 benchmark/production.py | cmp - benchmark/producer-prime.json
link-producer:
	set -o pipefail; taskset -c $${CPU:-18} python3 benchmark/production.py --link build/attribution | cmp - benchmark/fermat-prefix.tsv

.PHONY: test-attribution attribute-fermat attribute-norms norm-rule-history
norm-rule-history: build/claim-rules
	set -o pipefail && taskset -c $${CPU:-17} python3 benchmark/attribution.py --rule-history | cmp - benchmark/fermat-norm-history.json
attribute-norms: test-attribution
	ulimit -s 262144 && set -o pipefail && taskset -c $${CPU:-17} python3 benchmark/attribution.py --collect-norms | cmp - benchmark/fermat-norm-files.tsv
test-attribution: shortening-tools build/retained build/claim-rules test-join
	taskset -c $${CPU:-18} python3 tests/attribution.py
attribute-fermat: test-attribution
	ulimit -s 262144 && set -o pipefail && taskset -c $${CPU:-17} python3 benchmark/attribution.py --collect | cmp - benchmark/fermat-files.tsv
.PHONY: test-reduce reduce-fermat test-reduction-report
test-reduction-report:
	set -o pipefail; python3 benchmark/reduction_report.py | cmp - benchmark/REDUCTIONS.md
test-reduce: shortening-tools build/align test-reduction-report
	taskset -c $${CPU:-18} python3 tests/reduce.py
reduce-fermat: shortening-tools build/align
	ulimit -s 262144 && taskset -c $${CPU:-17} python3 benchmark/reduce.py --through $(or $(THROUGH),atoms)
test-shortening: shortening-tools
	python3 tests/footprint.py
	set -o pipefail; taskset -c $${CPU:-18} python3 benchmark/shortening.py prime | cmp - benchmark/shortening-prime.json
shorten-fermat: shortening-tools
	ulimit -s 262144 && taskset -c $${CPU:-17} python3 benchmark/shortening.py fermat $(if $(filter 1,$(KEEP)),--keep) >build/shortening-fermat.json
.PHONY: bench-subsumed bench-instances bench-instances-snapshot
.PHONY: bench-closed-snapshot bench-closed
.PHONY: bench-atoms-snapshot bench-fused-atoms bench-fused-base
bench-atoms-snapshot: checker reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot --atoms build/reference-snapshot/holtrace-verify build/verified-holtrace build/fermat-atoms.50 >build/paired-atoms-snapshot.json
bench-fused-atoms: checker fused-checker reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot --atoms build/reference-snapshot/holtrace-verify build/checker-fused build/fermat-atoms.50 >build/paired-fused-atoms.json
.PHONY: bench-fused-partition bench-fused-no-hints
bench-fused-partition: checker fused-checker reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot --atoms-partitioned build/reference-snapshot/holtrace-verify build/checker-fused build/fermat-atoms-partitioned.50 >build/paired-fused-partition.json
bench-fused-no-hints: checker fused-checker build/measure
	CPU=$${CPU:-11} python3 benchmark/matched.py fused >build/fused-no-hints.json
bench-fused-base: fused-checker build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --base build/holtrace-20261122/holtrace-verify build/checker-fused build/fermat-pruned.50 >build/paired-fused-base.json
.PHONY: bench-lambda-snapshot
bench-lambda-snapshot: checker reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot --lambda build/reference-snapshot/holtrace-verify build/verified-holtrace build/fermat-lambda.50 >build/paired-lambda-snapshot.json
bench-closed-snapshot: checker reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot --closed build/reference-snapshot/holtrace-verify build/verified-holtrace build/fermat-closed.50 >build/paired-closed-snapshot.json
bench-closed: checker build/measure
	CPU=$${CPU:-14} python3 benchmark/shortened-pairs.py fermat --closed >build/closed-pairs.json
	python3 benchmark/shortened-pairs.py --summary build/closed-pairs.json
bench-instances-snapshot: checker reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot --instances build/reference-snapshot/holtrace-verify build/verified-holtrace build/fermat-instances.50 >build/paired-instances-snapshot.json
bench-instances: checker build/measure
	CPU=$${CPU:-14} python3 benchmark/shortened-pairs.py fermat --instances >build/instances-pairs.json
	python3 benchmark/shortened-pairs.py --summary build/instances-pairs.json
bench-subsumed: checker build/measure
	CPU=$${CPU:-13} python3 benchmark/shortened-pairs.py fermat --subsume >build/subsumed-pairs.json
	python3 benchmark/shortened-pairs.py --summary build/subsumed-pairs.json
bench-shortened: checker build/measure
	CPU=$${CPU:-17} python3 benchmark/shortened-pairs.py fermat >build/shortened-pairs.json
	python3 benchmark/shortened-pairs.py --summary build/shortened-pairs.json
test-checker: checker build/octets-4-test
	build/octets-4-test
	build/octets-4-test build/prime.50
	taskset -c $${CPU:-17} build/verified-holtrace prime build/prime.50
	taskset -c $${CPU:-17} build/verified-holtrace --huge-pages prime build/prime.50
test-checker-memory: checker
	python3 tests/typed_memory.py
test-checker-entry: test-checker
	taskset -c $${CPU:-17} python3 tests/anchors.py build/verified-holtrace
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup --target prime build/verified-holtrace build/prime.50
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup --target multi build/verified-holtrace build/multi.50
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup build/verified-holtrace build/fermat-pruned.50
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup --huge-pages build/verified-holtrace build/fermat-pruned.50

.PHONY: test-fused-checker test-fused-cosim bench-fused-full
test-fused-checker: checker fused-checker
	python3 tests/forms.py --fused | cmp - tests/forms-fused.md
	taskset -c $${CPU:-17} python3 tests/linked.py --fused
	taskset -c $${CPU:-17} python3 tests/entry.py --compact --startup --target prime build/checker-fused build/prime.50
test-fused-cosim: fused-checker
	tests/cosim.sh --fused
bench-fused-full: checker fused-checker build/measure
	CPU=$${CPU:-17} python3 benchmark/matched.py fused --huge-pages >build/fused-full.json
.PHONY: profile-checker profile-fused
profile-fused:
	CPU=$${CPU:-14} python3 scripts/wide.py --checker --fused --profile
profile-checker:
	CPU=$${CPU:-17} python3 scripts/wide.py --checker --profile
.PHONY: bench-checker-snapshot bench-checker-base
bench-checker-snapshot: checker reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot build/reference-snapshot/holtrace-verify build/verified-holtrace build/fermat-pruned.50 >build/paired-checker-snapshot.json
bench-checker-base: checker build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --base build/holtrace-20261122/holtrace-verify build/verified-holtrace build/fermat-pruned.50 >build/paired-checker-base.json
.PHONY: bench-checker-sparse
bench-checker-sparse: checker reference-snapshot build/measure
	CPU=$${CPU:-17} python3 benchmark/paired.py --snapshot --sparse build/reference-snapshot/holtrace-verify build/verified-holtrace build/fermat-sparse.50 >build/paired-sparse-snapshot.json
	CPU=$${CPU:-17} python3 benchmark/paired.py --base --sparse build/holtrace-20261122/holtrace-verify build/verified-holtrace build/fermat-sparse.50 >build/paired-sparse-base.json
.PHONY: bench-checker-library
bench-checker-library: checker build/measure
	for job in prime multi; do \
		CPU=$${CPU:-17} python3 benchmark/paired.py --library $$job build/holtrace-20261122/holtrace-verify build/verified-holtrace build/$$job.50 >build/paired-checker-$$job.json || exit 1; \
	done

.PHONY: test-checker-forms test-checker-cosim
test-checker-forms: checker
	python3 tests/forms.py --checker | cmp - tests/forms-checker.md
test-checker-cosim: test-checker-forms
	tests/cosim.sh --checker

.PHONY: test-repack
build/repack: benchmark/repack.cpp benchmark/palette.hpp benchmark/merge.hpp benchmark/lift.hpp benchmark/native.hpp benchmark/schemes.hpp benchmark/pattern.hpp benchmark/shortcuts.hpp benchmark/tracefile.hpp benchmark/wire.hpp | build
	$(CXX) $(CFLAGS) -std=c++17 -o $@ $<
test-repack: checker build/repack
	taskset -c $${CPU:-17} python3 tests/repack.py
.PHONY: challenge-shared
challenge-shared: test-repack build/sequents build/measure
	test -e build/fermat-norms.50 || $(MAKE) challenge
	ulimit -s 262144 && CPU=$${CPU:-17} python3 benchmark/shared_proof.py $(if $(filter 1,$(FRESH)),--fresh)
.PHONY: challenge-lifted
challenge-lifted: test-repack build/measure
	test -e build/fermat-shared.50 || $(MAKE) challenge-shared
	ulimit -s 262144 && CPU=$${CPU:-17} python3 benchmark/shared_proof.py --lift $(if $(filter 1,$(FRESH)),--fresh)
.PHONY: challenge-merged
challenge-merged: test-repack build/measure build/sequents
	test -e build/fermat-lifted.50 || $(MAKE) challenge-lifted
	ulimit -s 262144 && CPU=$${CPU:-17} python3 benchmark/shared_proof.py --merge $(if $(filter 1,$(FRESH)),--fresh)
.PHONY: challenge-sparse
challenge-sparse: test-repack build/measure
	test -e build/fermat-merged.50 || $(MAKE) challenge-merged
	ulimit -s 262144 && CPU=$${CPU:-17} python3 benchmark/shared_proof.py --sparse $(if $(filter 1,$(FRESH)),--fresh)

# Large raw-file checks preserve the published image verbatim.
.PHONY: requests-large requests-stream link-requests-stream test-requests-large prove-requests-large
requests-stream: checker
	$(MAKE) link-requests-stream
requests-large: requests-stream
	$(CXX) $(CFLAGS) -std=c++17 src/scale_propose.cpp $(SCALE_OBJS) -o build/requests-large
prove-requests-large: audit
	python3 scripts/wide.py --checker --compose --requests

build/fermat.hints: scripts/fermat-hints.py tests/typed.tokens tests/anchors.tokens | build
	python3 $< $@

build/scale_relay.o: src/scale_relay.S | build
	$(CC) -c $< -o $@
build/scale_relay.bin: build/scale_relay.o
	objcopy -O binary -j .text $< $@

SCALE_OBJS = build/scale-memory.o build/scale-launch.o build/scale-call.o build/requests.o build/requests-diagnostic.o
link-requests-stream: build/requests.o build/requests-diagnostic.o build/scale_relay.bin build/typed-goals.h
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_HINT_SCAN -DHT_ADAPT -DHT_PAGE_OPTION -DHT_FILE_TASK -c src/typed_launch.c -o build/scale-memory.o
	$(CC) $(CFLAGS) -c src/scale_launch.c -o build/scale-launch.o
	$(CC) -c src/scale_call.S -o build/scale-call.o
	$(CC) $(SCALE_OBJS) -o build/requests-stream

test-requests-large: requests-large requests build/fermat.hints
	$(MAKE) link-task-checker
	python3 scripts/check-requests-image.py --scale
	python3 scripts/check-requests-image.py --scale build/requests-stream
	python3 tests/requests-large.py

.PHONY: test-requests-fermat test-requests-entry
test-requests-fermat test-requests-entry: requests-stream build/fermat.hints
	python3 scripts/check-requests-image.py --scale build/requests-stream
	python3 tests/$(patsubst test-%,%,$@).py

.PHONY: requests-many link-requests-many prove-requests-many
prove-requests-many: audit
	python3 scripts/wide.py --checker --compose --many
requests-many: requests-stream
	$(MAKE) link-requests-many
link-requests-many:
	$(CC) $(CFLAGS) -c src/echo_launch.c -o build/echo-launch.o
	$(CXX) $(CFLAGS) -std=c++17 src/echo_propose.cpp build/echo-launch.o $(filter-out build/scale-launch.o,$(SCALE_OBJS)) -o build/requests-many

.PHONY: test-requests-many test-requests-many-fermat
test-requests-many test-requests-many-fermat: requests-many
	python3 scripts/check-requests-image.py --many
	python3 tests/$(patsubst test-%,%,$@).py

.PHONY: requests-arena link-requests-arena test-requests-arena test-requests-arena-fermat prove-requests-arena
prove-requests-arena: audit
	python3 scripts/wide.py --checker --compose --arena
build/reserve.o: src/reserve.S | build
	$(CC) -c $< -o $@
build/reserve.bin: build/reserve.o
	objcopy -O binary -j .text $< $@
build/reserve-test: tests/reserve.c tests/reserve.S build/reserve.bin
	$(CC) $(CFLAGS) tests/reserve.c tests/reserve.S -o $@
requests-arena: checker
	$(MAKE) link-requests-arena
link-requests-arena: build/requests.o build/requests-diagnostic.o build/scale_relay.bin build/reserve.bin build/typed-goals.h
	$(CC) -DHT_RESERVE -c src/scale_call.S -o build/reserve-call.o
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_RESERVE -c src/echo_launch.c -o build/reserve-launch.o
	$(CXX) $(CFLAGS) -std=c++17 src/echo_propose.cpp build/reserve-launch.o build/reserve-call.o build/requests.o build/requests-diagnostic.o -o build/requests-arena
test-requests-arena test-requests-arena-fermat: requests-arena
	python3 scripts/check-requests-image.py --arena
	python3 tests/$(subst test-requests-arena,requests-many,$@).py --arena

.PHONY: holtrace-goals holtrace-goals-small link-holtrace-goals-small test-holtrace-goals test-holtrace-goals-fermat prove-holtrace-goals
holtrace-goals: holtrace-goals-large
	test build/holtrace-goals-large -ef build/holtrace-goals || ln -f build/holtrace-goals-large build/holtrace-goals
	python3 scripts/check-requests-image.py --goals
holtrace-goals-small: checker
	$(MAKE) link-holtrace-goals-small
.PHONY: test-sheet-scan test-sheet-cosim
test-sheet-cosim: build/sheet.o
	tests/cosim.sh --sheet
build/test-sheet-scan: tests/sheet-scan.c tests/sheet-scan.S src/sheet.S | build
	$(CC) $(CFLAGS) tests/sheet-scan.c tests/sheet-scan.S -o $@
test-sheet-scan: build/test-sheet-scan
	$<
build/deck.o: src/deck.S | build
	$(CC) -c $< -o $@
build/sheet.o: src/sheet.S | build
	$(CC) -c $< -o $@
build/sheet-rq.o: src/requests.S | build
	$(CC) -DHT_SHEET -c $< -o $@
build/sheet-runtime.o: src/sheet_runtime.S src/requests.S src/sheet.S src/deck.S | build
	$(CC) -DHT_SHEET -c $< -o $@
build/sheet-diagnostic.o: src/requests.S | build
	$(CC) -DHT_SHEET -DRQ_DIAGNOSTIC -c $< -o $@
# The large-stack variant shares the search executable and all front-end
# objects. Its private work stack belongs to the single-call adapter.
.PHONY: holtrace-goals-large link-holtrace-goals-large
holtrace-goals-large: large-checker
	$(MAKE) link-holtrace-goals-large
link-holtrace-goals-large: SHEET_LARGE = -DHT_LARGE_STACK
link-holtrace-goals-large: SHEET_SUFFIX = -large
link-holtrace-goals-large: SHEET_OPTION = --large
link-holtrace-goals-small: SHEET_SUFFIX = -small
link-holtrace-goals-large link-holtrace-goals-small: build/deck.o build/sheet.o build/sheet-rq.o build/sheet-runtime.o build/sheet-diagnostic.o build/scale_relay.bin build/reserve.bin build/typed-goals.h build/anchors.h link-holtrace-goals-search
	python3 scripts/intro.py $(SHEET_OPTION)
	$(CC) -DHT_RESERVE -DHT_INTRO -DHT_SHEET $(SHEET_LARGE) -c src/scale_call.S -o build/sheet$(SHEET_SUFFIX)-call.o
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_RESERVE -DHT_GOALS -DHT_INTRO -DHT_SHEET $(SHEET_READER) -c src/echo_launch.c -o build/sheet$(SHEET_SUFFIX)-launch.o
	$(CC) $(CFLAGS) build/sheet$(SHEET_SUFFIX)-launch.o build/sheet$(SHEET_SUFFIX)-call.o $(SHEET_OBJECTS) build/sheet-runtime.o build/sheet-diagnostic.o -o build/holtrace-goals$(SHEET_SUFFIX)
	python3 scripts/check-requests-image.py --goals$(SHEET_SUFFIX)
.PHONY: diagnose-goals diagnose-goals-small
diagnose-goals: holtrace-goals
diagnose-goals-small: holtrace-goals-small
# Attach the explanation to the very same call object as the selected checker.
diagnose-goals: DIAG_STACK = large
diagnose-goals: DIAG_FRAMES = 65536
diagnose-goals-small: DIAG_STACK = small
diagnose-goals-small: DIAG_FRAMES = 1024
diagnose-goals diagnose-goals-small:
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_RESERVE -DHT_GOALS -DHT_INTRO -DHT_SHEET -DHT_TASK_LIMITS -c src/echo_launch.c -o build/sheet-$(DIAG_STACK)-limits.o
	$(CXX) $(CFLAGS) -std=c++17 -DHT_TASK_LIMITS -DHT_TASK_FRAMES=$(DIAG_FRAMES) src/task_limits.cpp build/sheet-$(DIAG_STACK)-limits.o build/sheet-$(DIAG_STACK)-call.o build/sheet-runtime.o build/sheet-diagnostic.o -o build/$@
	python3 scripts/check-requests-image.py --goals-$(DIAG_STACK) build/$@
.PHONY: link-holtrace-goals-search test-large-stack
link-holtrace-goals-search: build/typed-goals.h build/anchors.h
	$(CC) $(CFLAGS) -Ibuild -c src/echo_search.c -o build/sheet-search.o
	$(CXX) $(CFLAGS) -std=c++17 -Ibuild -DHT_GOALS -DHT_INTRO -DHT_SHEET src/echo_propose.cpp build/sheet-search.o -o build/holtrace-goals-search
test-large-stack: goals-checker-large task-checker-large diagnose-goals diagnose-goals-small
	python3 tests/goals.py --binary build/check-large
	python3 tests/goal-intro.py --goals --large
	python3 tests/large_stack.py
test-holtrace-goals: holtrace-goals build/reserve-test test-sheet-scan
	python3 scripts/check-requests-image.py --goals
	python3 tests/goals-profile.py build/holtrace-goals 65536
	build/reserve-test
	python3 tests/requests.py --goals
	python3 tests/requests-many.py --goals
	python3 tests/goal-route.py
	python3 tests/goal-intro.py --goals
	$(CC) $(CFLAGS) -Isrc tests/goals-filter.c build/sheet-search.o -o build/test-goals-filter
	python3 tests/goals-search.py --filter
test-holtrace-goals-fermat: holtrace-goals
	python3 scripts/check-requests-image.py --goals
	python3 tests/requests-many-fermat.py --goals
.PHONY: test-holtrace-goals-entry
test-holtrace-goals-entry: holtrace-goals
	python3 scripts/check-requests-image.py --goals
	python3 tests/goals-entry.py
prove-holtrace-goals: audit prove-goals-large
.PHONY: prove-holtrace-goals-small
prove-holtrace-goals-small: audit
	python3 scripts/wide.py --checker --compose --sheet

# Original checker with publication-time comparisons.
.PHONY: holtrace-goals-legacy link-holtrace-goals-legacy test-holtrace-goals-legacy test-holtrace-goals-legacy-fermat prove-holtrace-goals-legacy
holtrace-goals-legacy: checker
	$(MAKE) link-holtrace-goals-legacy
link-holtrace-goals-legacy: build/requests.o build/requests-diagnostic.o build/scale_relay.bin build/reserve.bin build/typed-goals.h build/anchors.h
	$(CC) -DHT_RESERVE -c src/scale_call.S -o build/goals-call.o
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_RESERVE -DHT_GOALS -c src/echo_launch.c -o build/goals-launch.o
	$(CXX) $(CFLAGS) -std=c++17 -Ibuild -DHT_GOALS src/echo_propose.cpp build/goals-launch.o build/goals-call.o build/requests.o build/requests-diagnostic.o -o build/holtrace-goals-legacy
test-holtrace-goals-legacy: holtrace-goals-legacy build/reserve-test
	python3 scripts/check-requests-image.py --legacy
	build/reserve-test
	python3 tests/requests.py --legacy
	python3 tests/requests-many.py --legacy
	python3 tests/goal-route.py --legacy
test-holtrace-goals-legacy-fermat: holtrace-goals-legacy
	python3 scripts/check-requests-image.py --legacy
	python3 tests/requests-many-fermat.py --legacy
.PHONY: test-holtrace-goals-legacy-entry
test-holtrace-goals-legacy-entry: holtrace-goals-legacy
	python3 scripts/check-requests-image.py --legacy
	python3 tests/goals-entry.py --legacy
prove-holtrace-goals-legacy: audit
	python3 scripts/wide.py --checker --compose --goals

# Independent image for traces pruned without retaining C, A or D claims.
.PHONY: holtrace-goals-intro link-holtrace-goals-intro prove-holtrace-goals-intro
.PHONY: test-holtrace-goals-intro test-holtrace-goals-intro-entry test-holtrace-goals-intro-fermat
holtrace-goals-intro: checker
	$(MAKE) link-holtrace-goals-intro
link-holtrace-goals-intro: build/requests.o build/requests-diagnostic.o build/scale_relay.bin build/reserve.bin build/typed-goals.h build/anchors.h
	python3 scripts/intro.py
	$(CC) -DHT_RESERVE -DHT_INTRO -c src/scale_call.S -o build/intro-call.o
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_RESERVE -DHT_GOALS -DHT_INTRO -c src/echo_launch.c -o build/intro-launch.o
	$(CXX) $(CFLAGS) -std=c++17 -Ibuild -DHT_GOALS -DHT_INTRO src/echo_propose.cpp build/intro-launch.o build/intro-call.o build/requests.o build/requests-diagnostic.o -o build/holtrace-goals-intro
	python3 scripts/check-requests-image.py --intro
test-holtrace-goals-intro: holtrace-goals-intro build/reserve-test
	build/reserve-test
	python3 tests/requests.py --intro
	python3 tests/requests-many.py --intro
	python3 tests/goal-route.py --intro
	python3 tests/goal-intro.py
test-holtrace-goals-intro-entry: holtrace-goals-intro
	python3 tests/goals-entry.py --intro --coin
test-holtrace-goals-intro-fermat: holtrace-goals-intro
	python3 tests/requests-many-fermat.py --intro
prove-holtrace-goals-intro: audit
	python3 scripts/wide.py --checker --compose --intro
