From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRunPrefixSamples DUTFrontendPipelineExecution DUTFrontendReachedAssume DUTFrontendPipelineWitness DUTFrontendPipelineInputRoute.
Module DUTFrontendLegalWitnessRun.



Theorem legal_origins choices inputs initial sample samples future final :
 NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] (0%num) [::] [::] (head (OX_C.zero_sample lo_module_0_ports) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last entry,NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history choices last final entry /\
 forall id store,entry=Some(id,store)-> DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id store /\ Store.acc (46224%num) store=[::true].
Proof.
 move=> Samples Initialize Along Run.
 have [last [entry [History Reached]]]:=NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.execute_nonempty choices _ initial sample samples final Initialize Run.
 exists last,entry. split; first exact History.
 move=> id store At.
 have Prefix:=Reached id store At.
 have FullPrefix : NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) id store.
 { destruct Prefix as [prefix [suffix [past_states [past_state [Whole [Length [Execute [Root Same]]]]]]]].
   exists prefix,(suffix++future),past_states,past_state. split.
   - by rewrite Samples Whole catA.
   - exact (conj Length (conj Execute (conj Root Same))). }
 have [_ Capture]:=DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.origin_has_capture _ _ _ _ History _ _ At.
 split; first exact Capture.
 exact (DUTFrontendReachedAssume.DUTFrontendReachedAssume.reached_capture_predicate _ _ _ _ _ Initialize Along FullPrefix Capture).
Qed.
Theorem valid_input_legal_source choices inputs initial sample samples future final phase previous current_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous current_inputs final) :
 NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] (0%num) [::] [::] (head (OX_C.zero_sample lo_module_0_ports) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] (0%num) (sample::samples) initial=Some final ->
 Store.acc (2223%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 exists (id:nat) store, DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id store /\ Store.acc (46224%num) store=[::true] /\
 Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=OX_C.fit (Fuint 64) (Store.acc (47213%num) store).
Proof.
 move=> Samples Initialize Along Run Valid.
 have [last [entry [History Legal]]]:=legal_origins _ _ _ _ _ _ _ Samples Initialize Along Run.
 have [Occupied Word]:=NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history_correspondence _ _ _ _ History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Route:=DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.input_valid view.
 rewrite Occupied Valid in Route.
 destruct entry as [[id store]|]; last discriminate Route.
 have [Event Allowed]:=Legal id store erefl.
 exists id,store. split; first exact Event. split; first exact Allowed.
 rewrite (DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.input_word view) (Word _ _ erefl) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
Print Assumptions legal_origins.
Print Assumptions valid_input_legal_source.
End DUTFrontendLegalWitnessRun.
