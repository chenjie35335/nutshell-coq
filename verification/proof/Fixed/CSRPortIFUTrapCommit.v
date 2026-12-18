From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortOwnerTypes CSRPortOwnerFlow DUTAdd64Cone CSRPortLocal CSRZero.
From NutFixed Require Import CSRPortCandidate CSRPortLaunch CSRPortResetFacts CSRPortForward CSRPortIssueEnable.
From NutFixed Require Import CSRPortUnitRetire ActualEdgeSnapshot CSRPortPCRegisters CSRPortPCCapture CSRPortPCRedirect
 CSRPortPCFIFO CSRPortIFURedirectCause.
From NutFixed Require Import CSRPortPCWGate.
Module CSRPortIFUTrapCommit.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortCommitRegisters.EventPortCommitRegisters EventPortCommit.EventPortCommit
 CSRPortForward.CSRPortForward CSRPortPCFIFO.CSRPortPCFIFO CSRPortIFURedirectCause.CSRPortIFURedirectCause.
Lemma p76042:chain S.table S.base regs 1 76042%num 2%num [::23538;94048;102334].
Proof. vm_compute;reflexivity. Qed.
Lemma p205:chain S.table S.base regs 1 205%num 2%num [::102773].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Pair.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation next:=(ActualEdgeSnapshot.snap w).
Theorem commit:
 is_zero (Store.acc 205%num x)=true ->clear x=false ->is_zero (Store.acc 8856%num x)=false ->
 is_zero (Store.acc 77895%num x)=false ->clear y=true.
Proof.
 move=> Reset Clean Active Trap.
 have Cause:cause x=true by rewrite /cause Trap;case:(is_zero (Store.acc 78459%num _)).
 have Clear:CSRPortData.CSRPortData.active x 76042%num=false.
 { unfold CSRPortData.CSRPortData.active,lane_store. unfold lane_store in Reset.
   by rewrite (path_value snap _ _ _ _ p76042) -(path_value snap _ _ _ _ p205) Reset. }
 have Valid:Store.acc 7567%num x=[::true].
 { unfold lane_store. unfold lane_store in Clean,Active.
   by rewrite (proj2 (valid_mux snap)) (CSRPortPCWGate.CSRPortPCWGate.cancelled snap) Clean Active. }
 have WB:=sent v ValidWB w Clear (proj1 (valid_mux snap)) Valid.
 have En:Store.acc 8321%num y = [::true].
 { cbn [reg lane_store] in WB. unfold lane_store. by rewrite (path_value next _ _ _ _ wb_valid) WB. }
 have Live:is_zero (Store.acc 8321%num y)=false by rewrite En.
 have Gate:=CSRPortPCRedirect.CSRPortPCRedirect.wire_live next Live.
 have Capture:=CSRPortPCCapture.CSRPortPCCapture.step v w CSRPortPCRegisters.CSRPortPCRegisters.Flag.
 rewrite (proj2 (valid_mux snap)) in Valid. injection Valid as Hit.
 have Use:=negbTE (proj2 (andP Hit)).
 unfold CSRPortPCCapture.CSRPortPCCapture.captured in Capture.
 cbn [CSRPortPCRegisters.CSRPortPCRegisters.enable lane_store] in Capture.
 rewrite Use in Capture.
 change (Store.acc 8315%num y=C.fit (Fuint 1) (Store.acc 8912%num x)) in Capture.
 unfold lane_store in Capture. unfold clear,lane_store.
 by rewrite Gate Capture (path_value snap _ _ _ _ CSRPortPCRedirect.CSRPortPCRedirect.flag) (raised snap Cause).
Qed.
End Pair.
Print Assumptions commit.
End CSRPortIFUTrapCommit.
