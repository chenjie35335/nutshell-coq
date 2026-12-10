From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueueOriginInstructionIndices DUTQueueIssueOrigin DUTQueueOriginView.
Module DUTQueueIssueInstructionSource.
Theorem execute_issue_instruction_source choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last state origins, LoCircuit.LoCircuit.state_at [::] final=Some state /\
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices last final origins /\
 (is_zero (Store.acc (8324%num) (LoCircuit.LoCircuit.current_values state))=false ->
 exists id second source_store, id<last /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id second source_store /\
 (forall field,field<5 -> Store.acc (DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input field) (LoCircuit.LoCircuit.current_values state)=
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value field (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second source_store)) /\
 Store.acc (8099%num) (LoCircuit.LoCircuit.current_values state)=DUTInstructionReadIndices.DUTInstructionReadIndices.selected1 second source_store /\
 Store.acc (8098%num) (LoCircuit.LoCircuit.current_values state)=DUTInstructionReadIndices.DUTInstructionReadIndices.selected2 second source_store).
Proof.
 intros Initialize Run.
 have [last [state [origins [Root [History Corr]]]]]:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.execute_nonempty_samples_packet_origins choices initial_inputs initial k sample samples final Initialize Run.
 have [state2 [slot [Root2 [Bound [Index Inputs]]]]]:=DUTQueuePacketExecution.DUTQueuePacketExecution.execute_nonempty_samples_packet_inputs choices initial_inputs initial k sample samples final Initialize Run.
 rewrite Root in Root2. have Equal:=Some_inj Root2. subst state2.
 exists last,state,origins. split; first exact Root. split; first exact History.
 intro Issue.
 have [previous [inputs [view _]]]:=DUTQueueOriginView.DUTQueueOriginView.history_view _ _ _ _ History.
 have RootView:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in RootView.
 have StateEqual:=Some_inj RootView. subst state.
 have Tail:to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=slot.
 { rewrite Index. exact (@to_nat_from_nat_bounded 2 slot Bound). }
 have [id [second [source_store [At [Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices last previous inputs final origins view History Issue.
 rewrite Tail in At.
 have Fields:forall field,field<5 -> Store.acc (DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input field) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value field (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second source_store).
 { intros field Field. rewrite (Inputs field (DUTQueuePacketOriginIssue.DUTQueuePacketOriginIssue.field_member field Field)) (Corr slot field Bound Field) At.
   unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value. apply ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. }
 have [Left Right]:=DUTQueueOriginInstructionIndices.DUTQueueOriginInstructionIndices.history_read_indices choices last final origins History slot Bound.
 rewrite At in Left,Right.
 exists id,second,source_store. split; first exact Earlier. split; first exact Capture. split; first exact Fields.
 have Input1:=Fields 1 (erefl true). have Input2:=Fields 2 (erefl true).
 rewrite Left in Input1. rewrite Right in Input2.
 exact (conj Input1 Input2).
Qed.
Print Assumptions execute_issue_instruction_source.
End DUTQueueIssueInstructionSource.
