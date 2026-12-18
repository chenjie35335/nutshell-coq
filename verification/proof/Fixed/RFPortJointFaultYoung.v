From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes CSRPortEntryRegister RFPortJointEntry.
From NutFixed Require Import RFPortJointNoAGates RFPortJointClockPins RFPortJointEntryHistory.
From NutFixed Require Import RFPortJointBits RFPortJointClockEX.
From NutFixed Require Import CSRPortPCCapture CSRPortPCRegisters RFPortJointFlushLine RFPortJointHazardClean.
From NutFixed Require Import RFPortJointClearStep RFPortJointFaultFire RFPortJointFaultDrive
 RFPortJointAlignFault RFPortJointHazardClear RFPortJointHazardFault RFPortJointHazardRedirect CSRPortData.
Module RFJointFaultYoung.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointClearStep.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Section Step.
Context {choices p0 p1 older i0 s0 i1 s1} (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(PCPortRegisters.PCPortRegisters.snap v).
Local Notation late:=(PCPortRegisters.PCPortRegisters.snap w).
Lemma valid:resident y -> is_zero (Store.acc 7680%num y)=false /\ is_zero (Store.acc 8920%num y)=true.
Proof.
 move=> [[Live _] [Warm _]]. unfold lane_store in Live,Warm |- *.
 rewrite (path_value late _ _ _ _ RFJointNoAGates.p8409) in Live.
 split;first exact (EventPortCommit.EventPortCommit.unfit _ _ Live).
 have [_ [P Width]]:=RFJointBits.raw late 8920%num 1072%num 1 1 RFJointHazardClean.m8920.
 have [_ [Q _]]:=RFJointBits.raw late 8350%num 1072%num 1 1 RFJointFlushLine.m8350.
 rewrite (proj1 (RFJointFlushLine.both late)) (path_value late _ _ _ _ RFJointNoAGates.p8351) Q -P in Warm.
 have Len:size (Store.acc 8920%num (C.current_values (view_state w))) = 1 by rewrite P;exact Width.
 by rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Len) in Warm.
Qed.
Theorem blocked:resident x ->resident y ->Store.acc 80153%num x=zeros 3 ->
 Store.acc 80211%num x=[::false] ->
 is_zero (Store.acc 1297%num x)=true /\ Store.acc 80464%num x=[::false].
Proof.
 move=> [[Live Unit] [_ Align]] Next Idle SC.
 have [Y Clear]:=valid Next.
 have [Warm [_ Prev]]:=RFJointHazardClean.clean v w Y.
 split;first exact Warm.
 have [b PF]:=RFJointClockPins.bit _ (proj2 (RFJointClockPins.a80464 snap)).
 destruct b;last exact PF.
 have [L D]:=proj2 (RFJointAlignFault.alignment snap) Align.
 have SC0:is_zero (Store.acc 80211%num x)=true by rewrite SC.
 have Valid:=RFJointFaultDrive.pulse snap Idle SC0 PF L D.
 have Fire:=RFJointFaultFire.fire snap Unit Live Valid.
 have Block:=RFJointHazardClear.blocked v w Y Fire Clear.
 have Off:CSRPortData.CSRPortData.active x 77895%num=false.
 { case E:(CSRPortData.CSRPortData.active _ _);last reflexivity.
   exfalso. exact (Block (RFJointHazardRedirect.raised snap E)). }
 have Ex:=EventPortCommit.EventPortCommit.csr_valid snap Prev Fire.
 have On:CSRPortData.CSRPortData.active x 75994%num=true.
 { unfold CSRPortData.CSRPortData.active,lane_store. by rewrite Ex. }
 have [No _]:=RFJointHazardFault.finish snap On Off.
 by rewrite (path_value snap _ _ _ _ RFJointHazardFault.pf) PF in No.
Qed.
End Step.
Print Assumptions blocked.
End RFJointFaultYoung.
