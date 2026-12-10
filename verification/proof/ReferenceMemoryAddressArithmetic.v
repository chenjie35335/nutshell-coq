From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Module ReferenceMemoryAddressArithmetic.
(* Exact truncating addition used by the ordinary memory address leaves.
   Operand widths are discharged from actual node typing by consumers. *)
Lemma add_tail64 choices phase path te store (sum tail left right:VarOrder.T):
 dut_add64_node_equation choices phase path te store
 (@Snode VarOrder.T sum(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T left)(@Eref VarOrder.T right))) ->
 dut_add64_node_equation choices phase path te store
 (@Snode VarOrder.T tail(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T sum))) ->
 TE.vtyp left te=Fuint 64 ->TE.vtyp right te=Fuint 64 ->
 size(Store.acc left store)=64 ->size(Store.acc right store)=64 ->
 Store.acc tail store=LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(Store.acc left store)(Store.acc right store)).
Proof.
 move=> AddEq TailEq LeftType RightType LeftSize RightSize.
 have [AddType AddValue] := dut_add64_node_legacy_value choices phase path te store _ _ AddEq (Logic.eq_refl true).
 have [_ TailValue] := dut_add64_node_legacy_value choices phase path te store _ _ TailEq (Logic.eq_refl true).
 cbn [LoFirrtl.type_of_fexpr] in AddType. rewrite LeftType RightType in AddType.
 change (TE.vtyp (sum) te = Fuint 65) in AddType.
 change (Store.acc (sum) store = LoCircuit.LoCircuit.fit
 (LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (left)) (@Eref VarOrder.T (right))) te)
 (LoFirrtl.ebinop_op Badd (TE.vtyp (left) te) (TE.vtyp (right) te)
 (Store.acc (left) store) (Store.acc (right) store))) in AddValue.
 cbn [LoFirrtl.type_of_fexpr] in AddValue. rewrite LeftType RightType in AddValue.
 change (Store.acc (sum) store = LoCircuit.LoCircuit.fit (Fuint 65)
 (LoFirrtl.addB_ext (Store.acc (left) store) (Store.acc (right) store))) in AddValue.
 have SumSize : size (LoFirrtl.addB_ext (Store.acc (left) store) (Store.acc (right) store)) = 65%nat.
 { by rewrite LoFirrtl.size_addB_ext LeftSize RightSize. }
 rewrite (dut_fit_at_width _ _ SumSize) in AddValue.
 change (Store.acc (tail) store = LoCircuit.LoCircuit.fit
 (LoFirrtl.type_of_fexpr (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (sum))) te)
 (LoFirrtl.eunop_op (Utail 1) (TE.vtyp (sum) te) (Store.acc (sum) store))) in TailValue.
 cbn [LoFirrtl.type_of_fexpr] in TailValue. rewrite AddType in TailValue.
 change (Store.acc (tail) store = LoCircuit.LoCircuit.fit (Fuint 64)
 (low (size (Store.acc (sum) store) - 1) (Store.acc (sum) store))) in TailValue.
 rewrite AddValue SumSize in TailValue.
 change (Store.acc (tail) store = LoCircuit.LoCircuit.fit (Fuint 64)
 (low 64 (LoFirrtl.addB_ext (Store.acc (left) store) (Store.acc (right) store)))) in TailValue.
 rewrite dut_fit_uint_low low_low in TailValue; last reflexivity.
 rewrite TailValue dut_fit_uint_low. reflexivity.
Qed.
Print Assumptions add_tail64.
End ReferenceMemoryAddressArithmetic.
