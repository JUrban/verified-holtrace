(* The archive is indexed by logical term slots. This lemma preserves
   the archive for the same slot map. An independent liveness argument
   is needed before overwriting anything reachable through that map. *)
needs "../outer-proof/footprint.ml";;
needs "../outer-proof/claim_frame.ml";;
needs "../outer-proof/visit_run.ml";;

let HT_ARCHIVE_FOOTPRINT = prove
 (`!cells ends used tms db.
     ht_footprint [(cells,8*used);(ends,8*SUC(LENGTH db))]
                  (ht_archive cells ends used tms db)`,
  REWRITE_TAC[ht_footprint] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HT_ARCHIVE_KEEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC HT_AGREE_WORDS THEN
  EXISTS_TAC `[(cells:int64,8*used);(ends:int64,8*SUC(LENGTH(db:(term list#term)list)))]` THEN
  ASM_REWRITE_TAC[MEM]);;

let HT_ARCHIVE_SCRATCH = prove
 (`!regions:A->int64#num. !names c e z cells ends used tms db stack s t.
    PAIRWISE nonoverlapping (MAP regions names) /\
    MEM c names /\ MEM e names /\ MEM z names /\ ~(c = z) /\ ~(e = z) /\
    regions c = (cells,8*used) /\ regions e = (ends,8*SUC(LENGTH db)) /\
    regions z = (ht_visit_area stack,3145728) /\
    ht_archive cells ends used tms db s /\ ht_visit_post stack s t ==>
    ht_archive cells ends used tms db t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_visit_post] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_NAMED_FRAME THEN MAP_EVERY EXISTS_TAC
    [`regions:A->int64#num`;`names:A list`;`[c;e]:A list`;`[z]:A list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ALL;ALLPAIRS;MAP;HT_ARCHIVE_FOOTPRINT]);;

let HT_ARENA_FOOTPRINT = prove
 (`!base xs. ht_footprint [(base,8*LENGTH xs)] (ht_arena base xs)`,
  REWRITE_TAC[ht_footprint] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HT_KEEP_ARENA THEN MAP_EVERY EXISTS_TAC [`LENGTH(xs:int64 list)`;`s:x86state`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC HT_AGREE_WORDS THEN
  EXISTS_TAC `[(base:int64,8*LENGTH(xs:int64 list))]` THEN ASM_REWRITE_TAC[MEM]);;

let HT_ARENA_POP = prove
 (`!base temps live s. ht_arena base (APPEND temps live) s ==> ht_arena base live s`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[HT_ARENA_CONS;APPEND] THEN ASM_MESON_TAC[]);;

let HT_ARENA_REUSE = prove
 (`!base temps live s t.
    8 * (LENGTH temps + LENGTH live) <= 2 EXP 64 /\
    ht_arena base (APPEND temps live) s /\
    ht_protected [(word_add base (word(8 * LENGTH live)),8 * LENGTH temps)] s t ==>
    ht_arena base live t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`[(base:int64,8*LENGTH(live:int64 list))]`;
    `[(word_add (base:int64) (word(8*LENGTH(live:int64 list))),8*LENGTH(temps:int64 list))]`;
    `s:x86state`] THEN
  ASM_REWRITE_TAC[HT_ARENA_FOOTPRINT;ALLPAIRS;ALL] THEN CONJ_TAC THENL
   [NONOVERLAPPING_TAC; ASM_MESON_TAC[HT_ARENA_POP]]);;

(* Include the context header and all reserved capacities. No expansion
   of ht_archive or MAYCHANGE is needed at the call site. *)
let HT_STORE_SCRATCH = prove
 (`!stack pre post.
    ensures x86 pre post (ht_visit_post stack) ==>
    !regions:A->int64#num. !names header data offsets work ctx cells ends room limit tms db.
    PAIRWISE nonoverlapping (MAP regions names) /\
    MEM header names /\ MEM data names /\ MEM offsets names /\ MEM work names /\
    ~(header = work) /\ ~(data = work) /\ ~(offsets = work) /\
    MAP regions [header;data;offsets] = ht_proof_regions ctx cells ends room limit /\
    regions work = (ht_visit_area stack,3145728) ==>
    ensures x86
      (\s. pre s /\ ht_proof_store ctx cells ends room limit tms db s)
      (\s. post s /\ ht_proof_store ctx cells ends room limit tms db s)
      (ht_visit_post stack)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_NAMED_ENSURES THEN MAP_EVERY EXISTS_TAC
    [`regions:A->int64#num`;`names:A list`;`[header;data;offsets]:A list`;`[work]:A list`] THEN
  ASM_REWRITE_TAC[ALL;ALLPAIRS;ETA_AX;HT_STORE_FOOTPRINT] THEN
  ASM_REWRITE_TAC[MAP;ht_visit_post] THEN MESON_TAC[]);;
