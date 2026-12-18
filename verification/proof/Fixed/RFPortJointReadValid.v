From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortJointReadRows RFPortLoadReference.
From NutFixed Require Import RFPortJointReadSource RFPortJointReadMask RFPortJointReadTree
 RFPortJointReady RFPortJointReadyCone FixedCSRCommon.
Module RFJointReadValid.
Import RFJointReadRows.
Lemma final_driver: List.In (node 19044%num (mux 11610%num 19187%num 19186%num)) lo_module_0_stmts.
Proof.
 have M:nth (@Sskip VarOrder.T) lo_module_0_stmts 85602=node 19044%num (mux 11610%num 19187%num 19186%num)
 by vm_compute;reflexivity.
 rewrite -M. apply FixedCSRCommon.FixedCSRCommon.nth_list_member. vm_compute;reflexivity.
Qed.
Lemma alias: List.In (node 13841%num (ref 19044%num)) lo_module_0_stmts.
Proof.
 have M:nth (@Sskip VarOrder.T) lo_module_0_stmts 85803=node 13841%num (ref 19044%num)
 by vm_compute;reflexivity.
 rewrite -M. apply FixedCSRCommon.FixedCSRCommon.nth_list_member. vm_compute;reflexivity.
Qed.
Lemma route:chain S.table S.base regs 1 10112%num 13841%num [::90172;88490].
Proof. vm_compute;reflexivity. Qed.
Lemma listed k:List.In k RFJointReadRows.lanes.
Proof. destruct k;cbn [RFJointReadRows.lanes List.In];tauto. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module writes.
Section Edge.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem request e k:selected e s=Some (ReferenceLoads.output k) ->
 Store.acc 10112%num s=[::true].
Proof.
 move=> Sel. have [Live [Gate Permit]]:=RFJointReadSource.source _ _ _ Sel.
 have Unique:@RFJointReadTree.onehot state.
 { move=> a b Left Right. exact (RFJointReadMask.disjoint a b _
     (RFJointReadMask.from_gate snap a Left) (RFJointReadMask.from_gate snap b Right)). }
 have [Ty Use]:=RFJointReadTree.tree snap _ Unique RFJointReadTree.connected.
 have Root:Store.acc 19187%num s=[::true]:=Use k (listed k) Gate Permit.
 have Fallback:=S.nodes snap _ _ RFJointReadTree.fallback.
 have Driver:=S.nodes snap _ _ final_driver.
 have [T U]:=RFJointReadTree.choose 19044%num 11610%num 19187%num 19186%num Driver Ty (proj1 Fallback).
 have [_ A]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ alias) Logic.eq_refl.
 change (Store.acc 13841%num s=C.fit (TE.vtyp 19044%num te) (Store.acc 19044%num s)) in A.
 by rewrite (path_value snap _ _ _ _ route) A T U Live Root.
Qed.
Theorem released e k:selected e s=Some (ReferenceLoads.output k) -> RFJointReady.requested true s=true.
Proof.
 move=> Sel. by rewrite /RFJointReady.requested /RFJointReady.event /RFJointReadyCone.request (request _ _ Sel).
Qed.
End Edge.
Print Assumptions request.
Print Assumptions released.
End RFJointReadValid.
