From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
(* IBase.scala:168, actual RV64 reference addition and truncation nodes.
   Operand-read correspondence and instruction arbitration are separate obligations. *)
Theorem reference_addi_arithmetic choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_30166 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_30167 ->
 TE.vtyp (34915%num) te = Fuint 64 -> TE.vtyp (23896%num) te = Fuint 64 ->
 size (Store.acc (34915%num) store) = 64%nat ->
 size (Store.acc (23896%num) store) = 64%nat ->
 to_Zpos (Store.acc (34686%num) store) =
 ((to_Zpos (Store.acc (34915%num) store) + to_Zpos (Store.acc (23896%num) store)) mod 2 ^ 64)%Z.
Proof.
 move=> AddEq TailEq LeftType RightType LeftSize RightSize.
 have [AddType AddValue] := dut_add64_node_legacy_value choices phase path te store _ _ AddEq (Logic.eq_refl true).
 have [_ TailValue] := dut_add64_node_legacy_value choices phase path te store _ _ TailEq (Logic.eq_refl true).
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in AddType. rewrite LeftType RightType in AddType.
 change (TE.vtyp (34914%num) te = Fuint 65) in AddType.
 change (Store.acc (34914%num) store = DAC.fit
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (34915%num)) (@Eref VarOrder.T (23896%num))) te)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (34915%num) te) (TE.vtyp (23896%num) te)
 (Store.acc (34915%num) store) (Store.acc (23896%num) store))) in AddValue.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in AddValue. rewrite LeftType RightType in AddValue.
 change (Store.acc (34914%num) store = DAC.fit (Fuint 65)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext (Store.acc (34915%num) store) (Store.acc (23896%num) store))) in AddValue.
 have SumSize : size (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext (Store.acc (34915%num) store) (Store.acc (23896%num) store)) = 65%nat.
 { by rewrite firrtl.Firrtl_with_implicit_widths.LoFirrtl.size_addB_ext LeftSize RightSize. }
 rewrite (dut_fit_at_width _ _ SumSize) in AddValue.
 change (Store.acc (34686%num) store = DAC.fit
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (34914%num))) te)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Utail 1) (TE.vtyp (34914%num) te) (Store.acc (34914%num) store))) in TailValue.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in TailValue. rewrite AddType in TailValue.
 change (Store.acc (34686%num) store = DAC.fit (Fuint 64)
 (low (size (Store.acc (34914%num) store) - 1) (Store.acc (34914%num) store))) in TailValue.
 rewrite AddValue SumSize in TailValue.
 change (Store.acc (34686%num) store = DAC.fit (Fuint 64)
 (low 64 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext (Store.acc (34915%num) store) (Store.acc (23896%num) store)))) in TailValue.
 rewrite dut_fit_uint_low low_low in TailValue; last reflexivity.
 rewrite TailValue. exact (dut_add64_modular_value _ _).
Qed.
Print Assumptions reference_addi_arithmetic.
