From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require GeneralCommitObservation PipelineResetCoherence ActualReferenceReset.
From NutProof Require IMCExceptionEventHistory IMCExceptionFaultOwnerCommit.
Module IMCExceptionEventStartup.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionEventHistory.IMCExceptionEventHistory.
Import DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.
Local Opaque TE.vtyp Store.acc.

Section Startup.
Context {choices initial i0 s0 p1 i1 s1 p2 i2 s2}
 (first:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle 0) initial i0 s0)
 (second:edge_view choices p1 s0 i1 s1)
 (third:edge_view choices p2 s1 i2 s2).
Local Notation a := (lane_store first).
Local Notation b := (lane_store second).
Local Notation c := (lane_store third).
Hypothesis Reset:is_zero (Store.acc 1297%num a)=false.

Theorem first_delay :
 Store.acc 8462%num b=[::false] /\ Store.acc 9772%num b=[::false] /\ synced b.
Proof.
 have ResetWB:is_zero (Store.acc 7922%num a)=false
   by rewrite (proj2 (PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ first)).
 have Bubble:=GeneralCommitObservation.reference_valid_two_views_reset choices _ _ _ _ _ _ _ first second ResetWB.
 have Step:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.valid_step first second true.
 cbn [DUTEventValidBindings.DUTEventValidBindings.reg DUTEventValidBindings.DUTEventValidBindings.source] in Step.
 have Quiet:Store.acc 8462%num b=[::false]
   by rewrite (IMCExceptionFaultOwnerBus.IMCExceptionFaultOwnerBus.valid_bus second) Step Reset.
 split;first exact Quiet. split;first exact Bubble. move=> Clear. by rewrite Quiet Bubble.
Qed.

Theorem second_delay :
 Store.acc 8462%num c=[::false] /\ Store.acc 9772%num c=[::false] /\ synced c.
Proof.
 have Bubble:Store.acc 9772%num c=[::false]
   by rewrite (IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.commit_slot first second third)
      Reset /= andbF.
 have Quiet:Store.acc 8462%num c=[::false]
   by rewrite (IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.event_valid first second third) Reset.
 split;first exact Quiet. split;first exact Bubble. move=> Clear. by rewrite Quiet Bubble.
Qed.

Theorem history whole :
 reached choices initial whole 0 a -> reached choices initial whole 1 b ->
 reached choices initial whole 2 c -> prefix choices initial whole 2.
Proof.
 move=>At0 At1 At2.
 have Hot:is_zero(Store.acc 8902%num a)=false
   by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal first).
 have Start:=seed _ _ _ _ At0 Hot.
 have Next:=advance _ _ _ _ _ Start At1 (proj2 (proj2 first_delay)).
 exact(advance _ _ _ _ _ Next At2 (proj2 (proj2 second_delay))).
Qed.
End Startup.
End IMCExceptionEventStartup.
