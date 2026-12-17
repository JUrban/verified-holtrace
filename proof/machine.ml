needs "x86/proofs/base.ml";;
needs "../../proof/slice.ml";;
needs "../../proof/export.ml";;
needs "../../proof/combined.ml";;
needs "../../proof/scan.ml";;
needs "../../proof/bridge.ml";;
needs "../../proof/scan_read.ml";;
needs "../../proof/index.ml";;
needs "../../proof/index_contract.ml";;
needs "../../proof/arena.ml";;
needs "../../proof/fetch.ml";;
needs "../../proof/pool.ml";;
needs "../../proof/intern.ml";;
needs "../../proof/fast.ml";;
needs "../../proof/dag.ml";;
needs "../../proof/node.ml";;
needs "../../proof/calculate.ml";;

let HT_MACHINE_FUNCTIONAL = REWRITE_RULE[GSYM HT_CHECK_EXACT] HT_MACHINE_NATIVE;;
