From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueueIssueInstructionSource DUTDecodedInstructionSources.
Module DUTQueueIssueDecodedSource.
Theorem execute_issue_decoded_source choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last state origins, LoCircuit.LoCircuit.state_at [::] final=Some state /\
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices last final origins /\
 (is_zero (Store.acc (8324%num) (LoCircuit.LoCircuit.current_values state))=false ->
 exists id second source_store, id<last /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id second source_store /\
 (forall field,field<5 -> Store.acc (DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input field) (LoCircuit.LoCircuit.current_values state)=
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value field (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second source_store)) /\
 Store.acc (8099%num) (LoCircuit.LoCircuit.current_values state)=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 second source_store /\
 Store.acc (8098%num) (LoCircuit.LoCircuit.current_values state)=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 second source_store).
Proof.
 intros Initialize Run.
 have [last [state [origins [Root [History Source]]]]]:=DUTQueueIssueInstructionSource.DUTQueueIssueInstructionSource.execute_issue_instruction_source choices initial_inputs initial k sample samples final Initialize Run.
 exists last,state,origins. split; first exact Root. split; first exact History.
 intro Issue. have [id [second [source_store [Earlier [Capture [Fields [Left Right]]]]]]]:=Source Issue.
 have Saved:=Capture.
 destruct Capture as [older [inputs [past [prior [view [Prefix [Store [slot [Slot Event]]]]]]]]].
 subst source_store.
 have [Transport1 Transport2]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selection_transport view second.
 rewrite Transport1 in Left. rewrite Transport2 in Right.
 exists id,second,(ActualRegisterLane.ActualRegisterLane.lane_store view).
 exact (conj Earlier (conj Saved (conj Fields (conj Left Right)))).
Qed.
Print Assumptions execute_issue_decoded_source.
End DUTQueueIssueDecodedSource.
