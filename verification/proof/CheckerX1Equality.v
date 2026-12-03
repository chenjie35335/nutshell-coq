From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Theorem checker_x1_numeric_equality choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55390 ->
 TE.vtyp (8598%num) te = Fuint 64 -> TE.vtyp (9113%num) te = Fuint 64 ->
 size (Store.acc (8598%num) store) = 64 -> size (Store.acc (9113%num) store) = 64 ->
 to_Zpos (Store.acc (8598%num) store) = to_Zpos (Store.acc (9113%num) store) ->
 Store.acc (8768%num) store = [::true].
Proof.
 move=> Node LeftType RightType LeftSize RightSize Numeric.
 have Equal : Store.acc (8598%num) store = Store.acc (9113%num) store.
 { apply to_Zpos_inj_ss; [by rewrite LeftSize RightSize|exact Numeric]. }
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Node (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in Value. unfold DAC.value in Value.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in Value.
 rewrite LeftType RightType Equal in Value.
 cbn in Value.
 rewrite ?maxnn eqseqE eqxx in Value.
 exact Value.
Qed.
Print Assumptions checker_x1_numeric_equality.
