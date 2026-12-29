#use "candle/compat.ml";;
#use "candle/kernel.ml";;
new_type ("ind",0);;
new_constant ("@",mk_fun_ty (mk_fun_ty aty bool_ty) aty);;
#use "../../benchmark/candle/identity.ml";;
#use "../../benchmark/candle/expected.ml";;
#use "../../benchmark/candle/reader.ml";;
