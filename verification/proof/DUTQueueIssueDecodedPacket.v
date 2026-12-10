From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueueIssueDecodedSource DUTRawSourceKinds.
Module DUTQueueIssueDecodedPacket.
Theorem execute_issue_decoded_packet choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last state origins, LoCircuit.LoCircuit.state_at [::] final=Some state /\
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices last final origins /\
 (is_zero (Store.acc (8324%num) (LoCircuit.LoCircuit.current_values state))=false ->
 exists id second source_store, id<last /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id second source_store /\
 (forall field,field<5 -> Store.acc (DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input field) (LoCircuit.LoCircuit.current_values state)=
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value field (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second source_store)) /\
 Store.acc (8099%num) (LoCircuit.LoCircuit.current_values state)=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 second source_store /\
 Store.acc (8098%num) (LoCircuit.LoCircuit.current_values state)=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 second source_store /\
 Store.acc (8103%num) (LoCircuit.LoCircuit.current_values state)=[::DUTRawSourceKinds.DUTRawSourceKinds.kind1 second source_store] /\
 Store.acc (8102%num) (LoCircuit.LoCircuit.current_values state)=[::DUTRawSourceKinds.DUTRawSourceKinds.kind2 second source_store]).
Proof.
 intros Initialize Run.
 have [last [state [origins [Root [History Source]]]]]:=DUTQueueIssueDecodedSource.DUTQueueIssueDecodedSource.execute_issue_decoded_source choices initial_inputs initial k sample samples final Initialize Run.
 exists last,state,origins. split; first exact Root. split; first exact History.
 intro Issue. have [id [second [source_store [Earlier [Capture [Fields [Left Right]]]]]]]:=Source Issue.
 have Saved:=Capture.
 destruct Capture as [older [inputs [past [prior [view [Prefix [Store [slot [Slot Event]]]]]]]]].
 subst source_store.
 have [Kind1 Kind2]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view second.
 have Input1:=Fields 3 (erefl true). have Input2:=Fields 4 (erefl true).
 have Payload1:DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 3 (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second (ActualRegisterLane.ActualRegisterLane.lane_store view))=
 LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (DUTRawSourceKinds.DUTRawSourceKinds.input1 second) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct second; reflexivity. }
 have Payload2:DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 4 (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second (ActualRegisterLane.ActualRegisterLane.lane_store view))=
 LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (DUTRawSourceKinds.DUTRawSourceKinds.input2 second) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct second; reflexivity. }
 rewrite Payload1 Kind1 in Input1. rewrite Payload2 Kind2 in Input2.
 exists id,second,(ActualRegisterLane.ActualRegisterLane.lane_store view).
 exact (conj Earlier (conj Saved (conj Fields (conj Left (conj Right (conj Input1 Input2)))))).
Qed.
Print Assumptions execute_issue_decoded_packet.
End DUTQueueIssueDecodedPacket.
