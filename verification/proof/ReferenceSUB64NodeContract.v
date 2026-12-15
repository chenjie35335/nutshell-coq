From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.

From NutProof Require Import ReferenceSUBArithmetic.
Module ReferenceSUB64NodeContract.
Theorem actual_value choices phase path te store (left_id right_id sum_id tail_id:VarOrder.T) :
 dut_add64_node_equation choices phase path te store (@Snode VarOrder.T sum_id(@Eprim_binop VarOrder.T Bsub(@Eref VarOrder.T left_id)(@Eref VarOrder.T right_id))) ->
 dut_add64_node_equation choices phase path te store (@Snode VarOrder.T tail_id(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T sum_id))) ->
 TE.vtyp (left_id) te = Fuint 64 -> TE.vtyp (right_id) te = Fuint 64 ->
 size (Store.acc (left_id) store) = 64%nat ->
 size (Store.acc (right_id) store) = 64%nat ->
 to_Zpos (Store.acc (tail_id) store) =
 ((to_Zpos (Store.acc (left_id) store) - to_Zpos (Store.acc (right_id) store)) mod 2 ^ 64)%Z.
Proof.
 move=> AddEq TailEq LeftType RightType LeftSize RightSize.
 have [AddType AddValue] := dut_add64_node_legacy_value choices phase path te store _ _ AddEq (Logic.eq_refl true).
 have [_ TailValue] := dut_add64_node_legacy_value choices phase path te store _ _ TailEq (Logic.eq_refl true).
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in AddType. rewrite LeftType RightType in AddType.
 change (TE.vtyp (sum_id) te = Fuint 65) in AddType.
 change (Store.acc (sum_id) store = DAC.fit
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Bsub (@Eref VarOrder.T (left_id)) (@Eref VarOrder.T (right_id))) te)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bsub (TE.vtyp (left_id) te) (TE.vtyp (right_id) te)
 (Store.acc (left_id) store) (Store.acc (right_id) store))) in AddValue.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in AddValue. rewrite LeftType RightType in AddValue.
 change (Store.acc (sum_id) store = DAC.fit (Fuint 65)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext (Store.acc (left_id) store) (Store.acc (right_id) store))) in AddValue.
 have SumSize : size (firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext (Store.acc (left_id) store) (Store.acc (right_id) store)) = 65%nat.
 { by rewrite firrtl.Firrtl_with_implicit_widths.LoFirrtl.size_subB_ext LeftSize RightSize. }
 rewrite (dut_fit_at_width _ _ SumSize) in AddValue.
 change (Store.acc (tail_id) store = DAC.fit
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (sum_id))) te)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Utail 1) (TE.vtyp (sum_id) te) (Store.acc (sum_id) store))) in TailValue.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in TailValue. rewrite AddType in TailValue.
 change (Store.acc (tail_id) store = DAC.fit (Fuint 64)
 (low (size (Store.acc (sum_id) store) - 1) (Store.acc (sum_id) store))) in TailValue.
 rewrite AddValue SumSize in TailValue.
 change (Store.acc (tail_id) store = DAC.fit (Fuint 64)
 (low 64 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext (Store.acc (left_id) store) (Store.acc (right_id) store)))) in TailValue.
 rewrite dut_fit_uint_low low_low in TailValue; last reflexivity.
 rewrite TailValue. exact (reference_sub64_modular_value _ _ LeftSize RightSize).
Qed.
End ReferenceSUB64NodeContract.
