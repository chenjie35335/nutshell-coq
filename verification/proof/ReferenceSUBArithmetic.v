From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.

Module DAC:=LoCircuit.LoCircuit.
Lemma reference_sub64_low left right:
 size left=64%nat ->size right=64%nat ->low 64(firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext left right)=subB left right.
Proof.
 move=>Left Right. rewrite /firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext Left Right maxnn.
 change(low 64(subB(zext 1 left)(zext 1 right))=subB left right).
 have BL:64<=size(zext 1 left)by rewrite size_zext Left.
 have BR:64<=size(zext 1 right)by rewrite size_zext Right.
 rewrite(low_subB BL BR).
 have KL:low 64(zext 1 left)=left by rewrite -{1}Left low_zext.
 have KR:low 64(zext 1 right)=right by rewrite -{1}Right low_zext.
 by rewrite KL KR.
Qed.
Lemma reference_sub64_modular_value left right:
 size left=64%nat ->size right=64%nat ->
 to_Zpos(low 64(firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext left right))=((to_Zpos left-to_Zpos right)mod 2^64)%Z.
Proof.
 move=>Left Right. have Equal:size left=size right by rewrite Left Right.
 rewrite(reference_sub64_low _ _ Left Right)(to_Zpos_subB' Equal)Left. reflexivity.
Qed.
Theorem reference_sub_arithmetic choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_31849 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_31850 ->
 TE.vtyp (33284%num) te = Fuint 64 -> TE.vtyp (33283%num) te = Fuint 64 ->
 size (Store.acc (33284%num) store) = 64%nat ->
 size (Store.acc (33283%num) store) = 64%nat ->
 to_Zpos (Store.acc (33281%num) store) =
 ((to_Zpos (Store.acc (33284%num) store) - to_Zpos (Store.acc (33283%num) store)) mod 2 ^ 64)%Z.
Proof.
 move=> AddEq TailEq LeftType RightType LeftSize RightSize.
 have [AddType AddValue] := dut_add64_node_legacy_value choices phase path te store _ _ AddEq (Logic.eq_refl true).
 have [_ TailValue] := dut_add64_node_legacy_value choices phase path te store _ _ TailEq (Logic.eq_refl true).
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in AddType. rewrite LeftType RightType in AddType.
 change (TE.vtyp (33282%num) te = Fuint 65) in AddType.
 change (Store.acc (33282%num) store = DAC.fit
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Bsub (@Eref VarOrder.T (33284%num)) (@Eref VarOrder.T (33283%num))) te)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bsub (TE.vtyp (33284%num) te) (TE.vtyp (33283%num) te)
 (Store.acc (33284%num) store) (Store.acc (33283%num) store))) in AddValue.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in AddValue. rewrite LeftType RightType in AddValue.
 change (Store.acc (33282%num) store = DAC.fit (Fuint 65)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext (Store.acc (33284%num) store) (Store.acc (33283%num) store))) in AddValue.
 have SumSize : size (firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext (Store.acc (33284%num) store) (Store.acc (33283%num) store)) = 65%nat.
 { by rewrite firrtl.Firrtl_with_implicit_widths.LoFirrtl.size_subB_ext LeftSize RightSize. }
 rewrite (dut_fit_at_width _ _ SumSize) in AddValue.
 change (Store.acc (33281%num) store = DAC.fit
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (33282%num))) te)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Utail 1) (TE.vtyp (33282%num) te) (Store.acc (33282%num) store))) in TailValue.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in TailValue. rewrite AddType in TailValue.
 change (Store.acc (33281%num) store = DAC.fit (Fuint 64)
 (low (size (Store.acc (33282%num) store) - 1) (Store.acc (33282%num) store))) in TailValue.
 rewrite AddValue SumSize in TailValue.
 change (Store.acc (33281%num) store = DAC.fit (Fuint 64)
 (low 64 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext (Store.acc (33284%num) store) (Store.acc (33283%num) store)))) in TailValue.
 rewrite dut_fit_uint_low low_low in TailValue; last reflexivity.
 rewrite TailValue. exact (reference_sub64_modular_value _ _ LeftSize RightSize).
Qed.
Print Assumptions reference_sub_arithmetic.
