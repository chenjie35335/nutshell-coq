From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ParameterizedRFTransitionCone MisaReferenceModeInvariant MisaResetOverwriteAnchors MisaReferenceClockEffects MisaReferenceActualChoice MisaReferenceInitialValue MisaOldStateFeedback MisaRegisterObservation GeneralCommitObservation PipelineResetCoherence MscratchPhaseControl CSRResetBubbles.
Module MisaResetEpochRecovery.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module I:=MisaReferenceInitialValue.MisaReferenceInitialValue.
Module F:=MisaReferenceClockEffects.MisaReferenceClockEffects.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module O:=MisaOldStateFeedback.MisaOldStateFeedback.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma invalid_output {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 9772%num(A.lane_store view)=[::false] ->
 Store.acc 9848%num(A.lane_store view)=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store view)).
Proof.
 move=>Invalid. rewrite(S.actual_output_payload view)/S.choice_10205 /S.choice_14580 Invalid /=.
 change(C.fit(Fuint 64)(Store.acc 14662%num(A.lane_store view))=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store view))).
 by rewrite(F.actual_old view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma invalid_initial_next {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 9772%num(A.lane_store view)=[::false] ->Store.acc 9697%num(A.lane_store view)=I.initial ->
 Store.acc 9697%num(C.next_registers(V.view_state view))=I.initial.
Proof.
 move=>Invalid Current. rewrite(F.actual_next view)/S.choice_10205 /S.choice_14580 Invalid /= Current.
 by case:(is_zero(Store.acc 8902%num(A.lane_store view))).
Qed.
(* A real reset erases ALL older register disagreements, including those
   introduced by custom/override/fault/permission paths. Subsequent resets
   are unrestricted, and no already-matching prefix is assumed. *)
Theorem actual_reset_recovers_observation choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:V.edge_view choices p0 older i0 s0)
 (middle:V.edge_view choices p1 s0 i1 s1)
 (checker:V.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 41544%num(A.lane_store before))=false ->
 Store.acc 41911%num(A.lane_store middle)=I.initial /\
 Store.acc 9697%num(A.lane_store middle)=I.initial /\
 Store.acc 41912%num(A.lane_store checker)=I.initial /\
 Store.acc 9697%num(A.lane_store checker)=I.initial /\
 Store.acc 9848%num(A.lane_store checker)=I.initial /\
 Store.acc 9697%num(C.next_registers(V.view_state checker))=I.initial /\
 Store.acc 8704%num(A.lane_store checker)=[::true].
Proof.
 move=>Reset.
 have[Dut Ref]:=MisaResetOverwriteAnchors.MisaResetOverwriteAnchors.reset_recovers_common_registers choices p0 p1 older i0 s0 i1 s1 before middle Reset.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices p0 older i0 s0 before.
 have Gate:is_zero(Store.acc 7922%num(A.lane_store before))=false.
 { by rewrite CheckerReset -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal before). }
 have MiddleInvalid:=GeneralCommitObservation.reference_valid_two_views_reset choices p0 p1 older i0 s0 i1 s1 before middle Gate.
 have RefNext:=invalid_initial_next middle MiddleInvalid Ref.
 have RefCurrent:Store.acc 9697%num(A.lane_store checker)=I.initial.
 { by rewrite(O.adjacent_reference choices p1 p2 s0 i1 s1 i2 s2 middle checker)RefNext. }
 have Delayed:Store.acc 41912%num(A.lane_store checker)=I.initial.
 { by rewrite(O.adjacent_delay choices p1 p2 s0 i1 s1 i2 s2 middle checker)Dut. }
 have CheckerInvalid:=CSRResetBubbles.CSRResetBubbles.preceding_reset_bubble choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before middle checker(or_introl Reset).
 have Output:Store.acc 9848%num(A.lane_store checker)=I.initial by rewrite(invalid_output checker CheckerInvalid)RefCurrent.
 have Next:=invalid_initial_next checker CheckerInvalid RefCurrent.
 have Width:size(Store.acc 41912%num(A.lane_store checker)) = 64 by rewrite Delayed.
 have Equal:Store.acc 41912%num(A.lane_store checker)=Store.acc 9848%num(A.lane_store checker)by rewrite Delayed Output.
 have Predicate:=MisaRegisterObservation.MisaRegisterObservation.aligned_delay_predicate checker Width Equal.
 split;first exact Dut. split;first exact Ref. split;first exact Delayed. split;first exact RefCurrent.
 split;first exact Output. split;assumption.
Qed.
Theorem actual_reset_recovers_mode choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:V.edge_view choices p0 older i0 s0)
 (middle:V.edge_view choices p1 s0 i1 s1)
 (checker:V.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 41544%num(A.lane_store before))=false ->
 Store.acc 14551%num(A.lane_store middle)=from_nat 8 64 /\
 Store.acc 14551%num(A.lane_store checker)=from_nat 8 64.
Proof.
 move=>Reset.
 have Middle:Store.acc 9631%num(A.lane_store middle)=from_nat 8 64.
 { rewrite(MisaReferenceModeInvariant.MisaReferenceModeInvariant.adjacent choices p0 p1 older i0 s0 i1 s1 before middle)
   (MisaReferenceModeInvariant.MisaReferenceModeInvariant.actual_next before)
   (CSRResetBubbles.CSRResetBubbles.resets_equal before)Reset. reflexivity. }
 have Checker:Store.acc 9631%num(A.lane_store checker)=from_nat 8 64.
 { rewrite(MisaReferenceModeInvariant.MisaReferenceModeInvariant.adjacent choices p1 p2 s0 i1 s1 i2 s2 middle checker)
   (MisaReferenceModeInvariant.MisaReferenceModeInvariant.actual_next middle)Middle.
   by case:(is_zero(Store.acc 8902%num(A.lane_store middle))). }
 split.
 - by rewrite(MisaReferenceModeInvariant.MisaReferenceModeInvariant.actual_value middle)Middle.
 - by rewrite(MisaReferenceModeInvariant.MisaReferenceModeInvariant.actual_value checker)Checker.
Qed.
Print Assumptions actual_reset_recovers_observation.
End MisaResetEpochRecovery.
