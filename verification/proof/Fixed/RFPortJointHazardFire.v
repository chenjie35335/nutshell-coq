From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutProof Require DecoderMaskProjection.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import RFPortJointEntry EventPortCommit.
Module RFJointHazardFire.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Lemma t8421:check_wire S.table S.base 8421%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t8423:check_wire S.table S.base 8423%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t8430:check_wire S.table S.base 8430%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t8979:check_wire S.table S.base 8979%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p8423:chain S.table S.base regs 1 8423%num 8409%num [::94041;23199].
Proof. vm_compute;reflexivity. Qed.
Lemma p8430:chain S.table S.base regs 1 8430%num 76401%num [::23128].
Proof. vm_compute;reflexivity. Qed.
Lemma m16476:check_node dictionary lo_module_0_stmt_16476.
Proof. vm_compute;reflexivity. Qed.
Lemma m23079:check_node dictionary lo_module_0_stmt_23079.
Proof. vm_compute;reflexivity. Qed.
Lemma m23080:check_node dictionary lo_module_0_stmt_23080.
Proof. vm_compute;reflexivity. Qed.
Lemma m23081:check_node dictionary lo_module_0_stmt_23081.
Proof. vm_compute;reflexivity. Qed.
Lemma second a b :
 is_zero (C.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) a b))=false ->
 is_zero b=false.
Proof.
 rewrite RFJointEntry.comm. move=> En.
 exact (EventPortCommit.EventPortCommit.unfit _ _
  (EventPortCommit.EventPortCommit.first_active _ _ _ _ (EventPortCommit.EventPortCommit.unfit _ _ En))).
Qed.
Lemma masked b: C.fit (Fuint 1) (LoFirrtl.ebinop_op Bor (Fuint 1) (Fuint 1) [::false] (C.fit (Fuint 1) b))=C.fit (Fuint 1) b.
Proof. rewrite !fit_uint_low. case:b=>[|[] b];rewrite ?low1_cons ?low_nil;reflexivity. Qed.
Section Live.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Lemma valid: is_zero (Store.acc 81261%num s)=false -> Store.acc 8409%num s=[::true].
Proof.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16476)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A. cbn [LoFirrtl.type_of_fexpr] in A.
 rewrite (wire snap _ _ t8421) (wire snap _ _ t8423) in A.
 rewrite A (path_value snap _ _ _ _ p8423). move=> E.
 exact (EventPortCommit.EventPortCommit.bit_true _ (w8409 snap)
    (EventPortCommit.EventPortCommit.unfit _ _ (second _ _ E))).
Qed.
Theorem transfer : is_zero (Store.acc 8924%num s)=false -> is_zero (Store.acc 81261%num s)=false ->
 is_zero (Store.acc 8856%num s)=false.
Proof.
 move=> Issue Dep. have V0:=valid Dep.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93370)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A. cbn [LoFirrtl.type_of_fexpr] in A.
 rewrite (wire snap _ _ t8979) (wire snap _ _ t8430) in A.
 rewrite A (path_value snap _ _ _ _ p8430) in Issue.
 have Ready:=EventPortCommit.EventPortCommit.unfit _ _ (second _ _ Issue).
 have [TB B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m23079)) Logic.eq_refl.
 have [TC D]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m23080)) Logic.eq_refl.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m23081)) Logic.eq_refl.
 have [_ G]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93363)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in B.
 rewrite LoExpressionFacts.value_binary !value_ref in D.
 rewrite LoExpressionFacts.value_binary !value_ref in E.
 rewrite LoExpressionFacts.value_binary !value_ref in G.
 cbn [LoFirrtl.type_of_fexpr] in B,D,E,G,TB,TC.
 rewrite (wire snap _ _ t8409) V0 in B.
 rewrite (wire snap _ _ RFJointEntry.t8353) (wire snap _ _ RFJointEntry.t8918) in TC,D,G.
 change (TE.vtyp 76446%num te=Fuint 1) in TC.
 change (TE.vtyp 76447%num te=Fuint 1) in TB.
 change (Store.acc 76447%num s=[::false]) in B.
 rewrite TC TB B D masked in E.
 by rewrite (RFJointEntry.fire snap) G -E.
Qed.
End Live.
Print Assumptions transfer.
End RFJointHazardFire.
