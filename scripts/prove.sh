#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../build"
base=$PWD
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith" LINE_EDITOR=env
case $1 in
  machine)
    # Rename two Model identifiers already used by the x86 theory.
    for model in modelset semantics; do
        sed -e 's/\belement\b/ht_model_element/g' -e 's/\bch\b/ht_model_ch/g' \
            "hol-light/Model/$model.ml" > "$model.ml"
    done
    cd s2n-bignum
    file=../../proof/machine.ml
    audit='ht_check_table "../table.bin"; ht_check_digits "../digits.bin"; ht_check_shorts "../short.bin"; check_axioms(); if List.exists (fun th -> hyp th <> []) [HT_APPLY_CONTRACT;HT_APPLY_TYPED;HT_APPLY_SUBROUTINE;HT_APP_DECLARATION;HT_APP_CORRECT;HT_APP_SUBROUTINE;HT_REF_HALVES;HT_FUN_READ;HT_TYPE_NODE;HT_TY_CODEC;HT_DAG_EXTEND;HT_GRAPH_INTERN_POST;HT_NODE_DAG;HT_NODE_SUBROUTINE;HT_NODE_WIDE;HT_BIND_DAG;HT_BIND_CONTRACT;HT_BIND_SUBROUTINE;HT_HASH_BOUND;HT_FAST_DAG;HT_DAG_INTERN_POST;HT_DAG_INTERN;HT_DAG_EQUALITY;HT_DAG_WT;HT_PACK_INJ;HT_FAST_CONTRACT;HT_FAST_SUBROUTINE;HT_INTERN_CONTRACT;HT_INTERN_SUBROUTINE;HT_DICTIONARY_EMPTY;HT_INSERT_FULL;HT_INSERT_SUCCESS;HT_DICTIONARY;HT_INTERN_STABLE;HT_INTERN;HT_INTERN_FULL;HT_FIND_SUBROUTINE;HT_FETCH_CONTRACT;HT_FETCH_SUBROUTINE;HT_PUT_SUCCESS;HT_PUT_FULL;HT_GET_SUBROUTINE;HT_MACHINE_FUNCTIONAL;HT_INDEX_CONTRACT;HT_INDEX_SUBROUTINE;HT_SCAN_MAGNITUDE;HT_MACHINE_NATIVE;HT_GENERAL;HT_SCAN_SUBROUTINE;HT_MACHINE_SEMANTIC;HT_TABLE_OFFSET;HT_MACHINE;HT_WALK_SUBROUTINE;HT_ACCEPT;HT_ENV_OK] then failwith "open hypothesis" else print_endline "MACHINE_CHECKED";;'
    marker=MACHINE_CHECKED
    ;;
  semantic)
    file=../proof/semantic.ml
    audit='check_axioms(); if List.exists (fun th -> hyp th <> []) (HT_PURE_FILE_SEMANTIC :: ht_rejections @ ht_decl_rejections @ [HT_CONJ_SEMANTIC;HT_NAMED_SEMANTIC;HT_TRUTH_SEMANTIC;HT_NAMED_PURE;HT_NAMED_OMITTED;HT_ALIAS_REJECT;HT_ALIAS_EXPANSION;HT_NAMED_SOUND;HT_NAMED_STABLE;HT_ERASE_TYPE;HT_CONST_RIGID;HT_CHECK_DEFINITION_CASES;HT_TRUTH_EXPANDED;HT_OMITTED_EXPANDED;HT_EXPAND_SEMANTIC;HT_CTXREADER;HT_DEFINE_EXTEND;HT_ORIGIN_PRESERVED;HT_TYPE_INSTANCE;HT_DECL;HT_UNFOLD;HT_RHS_VISIBLE;HT_CHECK_SEMANTIC;HT_CHECK_EXACT;HT_CHECK_EXAMPLE;HT_CHECK_UNIQUE;HT_EVAL;HT_RESOLVED_SEMANTIC;HT_READER_UNIQUE;HT_RESOLVE;HT_READ_INFERENCE;HT_STREAM_CASES;HT_READ_PAIRS;HT_READ_CLAIM;HT_TERM_CASES;HT_READ_TMLINE;HT_TYPE_CASES;HT_READ_TYLINE;HT_SYMBOL;HT_FRAME;HT_PURE_FRAME;HT_READ_CASES;HT_READ_INDICES;HT_READ_INDEX;HT_READ_MAG;HT_SEMANTIC; HT_PURE_SEMANTIC; HT_NATIVE_EXAMPLE; HT_FINAL_LF; HT_INDEX_UNIQUE; HT_SHIFT_BOUND]) then failwith "open hypothesis" else print_endline "SEMANTIC_CHECKED";;'
    marker=SEMANTIC_CHECKED
    ;;
  *) exit 2 ;;
esac
log="$base/$1.log"
printf 'loadt "%s";;\n%s\n' "$file" "$audit" | "$base/hol-light/hol.sh" >"$log" 2>&1
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -aEx "(# *)?$marker" "$log"; then
    tail -40 "$log"
    exit 1
fi
