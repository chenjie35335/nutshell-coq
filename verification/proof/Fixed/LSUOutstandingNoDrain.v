From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution LSUResponseTransition LSUResponsePredecessor LSUResponseStateCone LSUResponseOutput.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import ActualEXNoDrainHistory RFPortJointBusyOrigin RFPortJointBusyHistory RFPortJointClearHistory LoadReportPipelineMath LSUReportPhaseGuards RFPortJointReady RFPortJointReadyCone.
Module LSUOutstandingNoDrain.
Local Opaque lo_module_0_stmts.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem observed choices inputs start xs rest phase previous sample states(view:edge_view choices phase previous sample states):
 ProtocolRun.initial_run choices inputs start ->lo_assumptions_along choices inputs ->
 RFJointClearHistory.page_ok choices inputs start ->
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++rest ->ProtocolRun.execute choices start xs previous ->
 RFJointBusyOrigin.pending(lane_store view) ->
 (~~is_zero(Store.acc 9943%num(lane_store view)) && ~~is_zero(Store.acc 9942%num(lane_store view)))=false.
Proof.
 move=> Init Along Page Split Exec Pending.
 have Clear:=RFJointClearHistory.no_abort choices inputs start Init Along Page.
 have[Owner Unit]:=RFJointBusyHistory.seen choices inputs start Init Along Clear xs rest previous phase sample states view Split Exec Pending.
 exact(ActualEXNoDrainHistory.ActualEXNoDrainHistory.observed choices _ start xs phase previous sample states view Init Exec Owner).
Qed.
Definition response s:=~~is_zero(Store.acc 1808%num s) && ~~is_zero(Store.acc 13%num s).
Definition drain s:=~~is_zero(Store.acc 9943%num s) && ~~is_zero(Store.acc 9942%num s).
Theorem permitted read_partial read_pending choices inputs start xs rest p0 p1 previous input state next_input next_state
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state):
 ProtocolRun.initial_run choices inputs start ->lo_assumptions_along choices inputs ->
 RFJointClearHistory.page_ok choices inputs start ->
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=rcons xs input++rest ->
 ProtocolRun.execute choices start xs previous ->ProtocolRun.execute choices start(rcons xs input)state ->
 (response(lane_store w)=true ->Store.acc 80458%num(lane_store w)=[::false;true]) ->
 LoadReportPipelineMath.LoadReportPipelineMath.permitted
 (LSUReportPhaseGuards.LSUReportPhaseGuards.partial(lane_store w) && read_partial)
 (LSUReportPhaseGuards.LSUReportPhaseGuards.normal(lane_store v) && read_pending)
 (drain(lane_store w))(response(lane_store w)).
Proof.
 move=> Init Along Page Split Before Current Wait.
 unfold LoadReportPipelineMath.LoadReportPipelineMath.permitted. split.
 - move=> Live. have[A B]:=LSUReportPhaseGuards.LSUReportPhaseGuards.waiting choices _ start xs p0 p1 previous input state next_input next_state v w Init Before(Wait Live).
   rewrite A B. split;reflexivity.
 - move=> Flush. case Live:(response(lane_store w));last reflexivity.
   have Pending:RFJointBusyOrigin.pending(lane_store w).
   { unfold RFJointBusyOrigin.pending. rewrite(Wait Live). discriminate. }
   have Quiet:=observed choices inputs start(rcons xs input)rest p1 state next_input next_state w Init Along Page Split Current Pending.
   change(drain(lane_store w)=false)in Quiet. rewrite Flush in Quiet. discriminate Quiet.
Qed.
Theorem release_is_read choices inputs start xs rest phase previous sample states(view:edge_view choices phase previous sample states):
 ProtocolRun.initial_run choices inputs start ->lo_assumptions_along choices inputs ->
 RFJointClearHistory.page_ok choices inputs start ->
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++rest ->ProtocolRun.execute choices start xs previous ->
 RFJointBusyOrigin.pending(lane_store view) ->
 RFJointReady.requested true(lane_store view)=~~is_zero(Store.acc 10112%num(lane_store view)).
Proof.
 move=> Init Along Page Split Exec Pending.
 have Quiet:=observed choices inputs start xs rest phase previous sample states view Init Along Page Split Exec Pending.
 unfold RFJointReady.requested,RFJointReadyCone.drain,RFJointReady.event,RFJointReadyCone.request.
 rewrite Quiet orbF. reflexivity.
Qed.
Print Assumptions observed.
Print Assumptions permitted.
Print Assumptions release_is_read.
End LSUOutstandingNoDrain.
