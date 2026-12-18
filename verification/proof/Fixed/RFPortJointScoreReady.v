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
From NutFixed Require Import RFPortJointHazardFire RFPortForwardTypes.
Module RFJointScoreReady.
Import CheckerRows.CheckerRows ForwardNodes RFForwardTypes ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma t8543:check_wire S.table S.base 8543%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p8979:chain S.table S.base regs 1 8979%num 81223%num [::16833].
Proof. vm_compute;reflexivity. Qed.
Lemma m16509:check_node dictionary lo_module_0_stmt_16509.
Proof. vm_compute;reflexivity. Qed.
Lemma m16510:check_node dictionary lo_module_0_stmt_16510.
Proof. vm_compute;reflexivity. Qed.
Lemma m16511:check_node dictionary lo_module_0_stmt_16511.
Proof. vm_compute;reflexivity. Qed.
Lemma m16514:check_node dictionary lo_module_0_stmt_16514.
Proof. vm_compute;reflexivity. Qed.
Lemma m16515:check_node dictionary lo_module_0_stmt_16515.
Proof. vm_compute;reflexivity. Qed.
Lemma m16516:check_node dictionary lo_module_0_stmt_16516.
Proof. vm_compute;reflexivity. Qed.
Lemma m16517:check_node dictionary lo_module_0_stmt_16517.
Proof. vm_compute;reflexivity. Qed.
Lemma m16518:check_node dictionary lo_module_0_stmt_16518.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Theorem ready {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let s:=C.current_values state in
 is_zero (Store.acc 8924%num s)=false ->
 is_zero (Store.acc 81405%num s)=false /\ is_zero (Store.acc 81403%num s)=false.
Proof.
 move=> s Issue.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93370)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A. cbn [LoFirrtl.type_of_fexpr] in A.
 rewrite (wire snap _ _ RFJointHazardFire.t8979) (wire snap _ _ RFJointHazardFire.t8430) in A.
 rewrite A (path_value snap _ _ _ _ p8979) in Issue.
 have Enabled:=EventPortCommit.EventPortCommit.unfit _ _
   (EventPortCommit.EventPortCommit.first_active _ _ _ _ (EventPortCommit.EventPortCommit.unfit _ _ Issue)).
 have [T16509 V16509]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16509)) Logic.eq_refl.
 have [T16510 V16510]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16510)) Logic.eq_refl.
 have [T16511 V16511]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16511)) Logic.eq_refl.
 have [T16514 V16514]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16514)) Logic.eq_refl.
 have [T16515 V16515]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16515)) Logic.eq_refl.
 have [T16516 V16516]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16516)) Logic.eq_refl.
 have [T16517 V16517]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16517)) Logic.eq_refl.
 have [T16518 V16518]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16518)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V16517.
 rewrite LoExpressionFacts.value_binary !value_ref in V16518.
 cbn [LoFirrtl.type_of_fexpr] in T16509,T16510,T16511,T16514,T16515,T16516,T16517,V16517,V16518.
 change (TE.vtyp 81411%num te=Fuint 1) in T16509.
 rewrite T16509 (t81210 snap) in T16510.
 change (TE.vtyp 81410%num te=Fuint 1) in T16510.
 rewrite T16510 (t81384 snap) in T16511.
 change (TE.vtyp 81405%num te=Fuint 1) in T16511.
 change (TE.vtyp 81407%num te=Fuint 1) in T16514.
 rewrite T16514 (t81209 snap) in T16515.
 change (TE.vtyp 81406%num te=Fuint 1) in T16515.
 rewrite T16515 (t81333 snap) in T16516.
 change (TE.vtyp 81403%num te=Fuint 1) in T16516.
 rewrite (wire snap _ _ t8543) T16511 in T16517.
 change (TE.vtyp 81404%num te=Fuint 1) in T16517.
 rewrite (wire snap _ _ t8543) T16511 in V16517.
 rewrite T16517 T16516 in V16518.
 rewrite V16518 in Enabled.
 have R:=RFJointHazardFire.second _ _ Enabled.
 have L:=EventPortCommit.EventPortCommit.first_active _ _ _ _ (EventPortCommit.EventPortCommit.unfit _ _ Enabled).
 rewrite V16517 in L. exact (conj (RFJointHazardFire.second _ _ L) R).
Qed.
Print Assumptions ready.
End RFJointScoreReady.
