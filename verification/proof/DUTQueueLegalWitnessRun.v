From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRunPrefixSamples LoExecuteLastEdge DUTQueuePacketExecutionPrefixes DUTFrontendLegalWitnessRun DUTQueueCaptureValid.
Module DUTQueueLegalWitnessRun.



Theorem reached_capture_legal_source choices inputs initial id second store :
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] (0%num) [::] [::] (head (OX_C.zero_sample lo_module_0_ports) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.DUTQueuePacketExecutionPrefixes.DUTQueuePacketExecutionPrefixes.reached choices initial (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) id store ->
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id second store ->
 exists frontend_id frontend_store,DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\ Store.acc (46224%num) frontend_store=[::true] /\
 Store.acc (3388%num) store=OX_C.fit (Fuint 64) (Store.acc (47213%num) frontend_store).
Proof.
 move=> Initialize Along [prefix [suffix [states [state [Whole [Length [PrefixRun [Root Same]]]]]]]] Capture.
 destruct prefix as [|sample samples]; first discriminate Length.
 have [last [previous [input Evaluate]]]:=LoExecuteLastEdge.LoExecuteLastEdge.nonempty_last_evaluation choices [::lo_module_0] (0%num) samples 0 sample initial states PrefixRun.
 have [view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have StateSame : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. inversion Root. reflexivity. }
 have StoreSame : store=ActualRegisterLane.ActualRegisterLane.lane_store view.
 { rewrite Same StateSame. reflexivity. }
 have Valid:=DUTQueueCaptureValid.DUTQueueCaptureValid.capture_valid _ _ _ _ Capture.
 rewrite StoreSame in Valid.
 have [frontend_id [frontend_store [Event [Legal Word]]]]:=DUTFrontendLegalWitnessRun.DUTFrontendLegalWitnessRun.valid_input_legal_source choices inputs initial sample samples suffix states (OX_F.Cycle last) previous input view Whole Initialize Along PrefixRun Valid.
 exists frontend_id,frontend_store. split; first exact Event. split; first exact Legal.
 rewrite StoreSame. exact Word.
Qed.
Theorem execute_legal_origins choices inputs initial sample samples future final :
 NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] (0%num) [::] [::] (head (OX_C.zero_sample lo_module_0_ports) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last origins,NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices last final origins /\
 forall position id second store,position < 4 -> origins position=NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second store ->
 exists frontend_id frontend_store,DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\ Store.acc (46224%num) frontend_store=[::true] /\
 Store.acc (3388%num) store=OX_C.fit (Fuint 64) (Store.acc (47213%num) frontend_store).
Proof.
 move=> Samples Initialize Along Run.
 have [last [origins [History Reached]]]:=NutProof.DUTQueuePacketExecutionPrefixes.DUTQueuePacketExecutionPrefixes.execute_nonempty choices _ initial sample samples final Initialize Run.
 exists last,origins. split; first exact History.
 move=> position id second store Bound At.
 have Prefix:=Reached position id second store At.
 have FullPrefix : NutProof.DUTQueuePacketExecutionPrefixes.DUTQueuePacketExecutionPrefixes.reached choices initial (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) id store.
 { destruct Prefix as [prefix [suffix [past_states [past_state [Whole [Length [Execute [Root Same]]]]]]]].
   exists prefix,(suffix++future),past_states,past_state. split.
   - by rewrite Samples Whole catA.
   - exact (conj Length (conj Execute (conj Root Same))). }
 have [_ Capture]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture _ _ _ _ History _ _ _ _ Bound At.
 exact (reached_capture_legal_source _ _ _ _ _ _ Initialize Along FullPrefix Capture).
Qed.
Print Assumptions reached_capture_legal_source.
Print Assumptions execute_legal_origins.
End DUTQueueLegalWitnessRun.
