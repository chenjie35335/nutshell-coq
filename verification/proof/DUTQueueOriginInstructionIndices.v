From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTInstructionReadIndices DUTRawRegisterSource DUTQueuePacketOriginIssue DUTQueuePacketOriginWitness.
Module DUTQueueOriginInstructionIndices.
Definition selected1 origin := match origin with DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared=>zeros 5 | DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket _ second store=>DUTInstructionReadIndices.DUTInstructionReadIndices.selected1 second store end.
Definition selected2 origin := match origin with DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared=>zeros 5 | DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket _ second store=>DUTInstructionReadIndices.DUTInstructionReadIndices.selected2 second store end.
Theorem history_read_indices choices k states origins :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 forall position, position < 4 ->
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 1 (origins position)=selected1 (origins position) /\
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 2 (origins position)=selected2 (origins position).
Proof.
 intros History position Bound.
 destruct (origins position) as [|id second store] eqn:At.
 - split; reflexivity.
 - have [_ Event]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture choices k states origins History position id second store Bound At.
   destruct Event as [older [inputs [past [prior [view [Prefix [Store [slot [Slot Capture]]]]]]]]].
   subst store. have [Left Right]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract view second.
   have [Selection1 Selection2]:=DUTInstructionReadIndices.DUTInstructionReadIndices.actual_selection view second.
   rewrite Selection1 in Left. rewrite Selection2 in Right.
   change (LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.index1 second) (ActualRegisterLane.ActualRegisterLane.lane_store view))=DUTInstructionReadIndices.DUTInstructionReadIndices.selected1 second (ActualRegisterLane.ActualRegisterLane.lane_store view) /\
    LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.index2 second) (ActualRegisterLane.ActualRegisterLane.lane_store view))=DUTInstructionReadIndices.DUTInstructionReadIndices.selected2 second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
   split.
   + rewrite Left. unfold DUTInstructionReadIndices.DUTInstructionReadIndices.selected1. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   + rewrite Right. unfold DUTInstructionReadIndices.DUTInstructionReadIndices.selected2. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem execute_nonempty_samples_issue_indices choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last state origins slot, LoCircuit.LoCircuit.state_at [::] final=Some state /\
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices last final origins /\ slot < 4 /\
 Store.acc (8378%num) (LoCircuit.LoCircuit.current_values state)=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 0 (origins slot) /\
 Store.acc (8099%num) (LoCircuit.LoCircuit.current_values state)=selected1 (origins slot) /\
 Store.acc (8098%num) (LoCircuit.LoCircuit.current_values state)=selected2 (origins slot).
Proof.
 intros Initialize Run.
 have [last [state [origins [slot [Root [History [Bound Inputs]]]]]]]:=DUTQueuePacketOriginIssue.DUTQueuePacketOriginIssue.execute_nonempty_samples_issue_origin choices initial_inputs initial k sample samples final Initialize Run.
 have [Left Right]:=history_read_indices choices last final origins History slot Bound.
 have Instruction:=Inputs 0 (erefl true).
 have Index1:=Inputs 1 (erefl true).
 have Index2:=Inputs 2 (erefl true).
 change (Store.acc (8378%num) (LoCircuit.LoCircuit.current_values state)=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 0 (origins slot)) in Instruction.
 change (Store.acc (8099%num) (LoCircuit.LoCircuit.current_values state)=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 1 (origins slot)) in Index1.
 change (Store.acc (8098%num) (LoCircuit.LoCircuit.current_values state)=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 2 (origins slot)) in Index2.
 rewrite Left in Index1. rewrite Right in Index2.
 exists last,state,origins,slot.
 exact (conj Root (conj History (conj Bound (conj Instruction (conj Index1 Index2))))).
Qed.
Print Assumptions history_read_indices.
Print Assumptions execute_nonempty_samples_issue_indices.
End DUTQueueOriginInstructionIndices.
