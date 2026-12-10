From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTQueueLegalWitnessRun DUTQueuePacketOriginIssue DUTQueueFunctionOriginIssue DUTQueueIssueOrigin DUTQueueOriginView DUTQueueNoSecondCapture.
Module DUTIssueLegalWitnessRun.
Module S:=LoRunPrefixSamples.LoRunPrefixSamples.
Module H:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Theorem execute_issue_legal_source choices inputs initial sample samples future final :
 S.samples inputs=(sample::samples)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] (0%num) [::] [::] (head (OX_C.zero_sample lo_module_0_ports) (S.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists state,OX_C.state_at [::] final=Some state /\
 (is_zero(Store.acc (8324%num)(OX_C.current_values state))=false ->
 exists frontend_id frontend_store,DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\ Store.acc (46224%num) frontend_store=[::true] /\
 Store.acc (8378%num)(OX_C.current_values state)=OX_C.fit (Fuint 64)(Store.acc (47213%num) frontend_store)).
Proof.
 move=> Samples Initialize Along Run.
 have [last [origins [History Legal]]]:=DUTQueueLegalWitnessRun.DUTQueueLegalWitnessRun.execute_legal_origins _ _ _ _ _ _ _ Samples Initialize Along Run.
 have [previous [inputs_now [view _]]]:=DUTQueueOriginView.DUTQueueOriginView.history_view _ _ _ _ History.
 exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 move=> Issue.
 have [Packets [slot [Bound [Index Fields]]]]:=DUTQueueFunctionOriginIssue.DUTQueueFunctionOriginIssue.history_packet_state _ _ _ _ History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Tail : to_nat(Store.acc (312%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=slot.
 { rewrite Index. exact (@to_nat_from_nat_bounded 2 slot Bound). }
 have [id [second [source_store [At [Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture _ _ _ _ _ _ view History Issue.
 rewrite Tail in At.
 have [frontend_id [frontend_store [Event [Allowed Word]]]]:=Legal slot id second source_store Bound At.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 exists frontend_id,frontend_store. split; first exact Event. split; first exact Allowed.
 have Instruction:=Fields 0 (DUTQueuePacketOriginIssue.DUTQueuePacketOriginIssue.field_member 0 erefl).
 change (Store.acc (8378%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=OX_C.fit (Fuint 64)(Store.acc (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.source 0 slot)(ActualRegisterLane.ActualRegisterLane.lane_store view))) in Instruction.
 rewrite Instruction (Packets slot 0 Bound erefl) At.
 change (OX_C.fit (Fuint 64)(OX_C.fit (Fuint 64)(Store.acc (3388%num) source_store))=OX_C.fit (Fuint 64)(Store.acc (47213%num) frontend_store)).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
Print Assumptions execute_issue_legal_source.
End DUTIssueLegalWitnessRun.
