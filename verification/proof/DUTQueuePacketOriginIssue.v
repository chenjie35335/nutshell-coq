From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueuePacketOriginHistory.
Module DUTQueuePacketOriginIssue.
Lemma field_member field : field < 5 -> List.In field DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.fields.
Proof.
 change (field < 5 -> List.In field [::0;1;2;3;4]).
 destruct field as [|[|[|[|[|field]]]]]; intro Bound;
 try (discriminate Bound); cbn [DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.fields List.In]; tauto.
Qed.
Theorem execute_nonempty_samples_issue_origin choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last state origins slot, LoCircuit.LoCircuit.state_at [::] final=Some state /\
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices last final origins /\ slot < 4 /\
 forall field, field < 5 ->
 Store.acc (DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input field) (LoCircuit.LoCircuit.current_values state)=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value field (origins slot).
Proof.
 intros Initialize Run.
 have [last [state [origins [Root [History Corr]]]]]:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.execute_nonempty_samples_packet_origins choices initial_inputs initial k sample samples final Initialize Run.
 have [state2 [slot [Root2 [Bound [Index Inputs]]]]]:=DUTQueuePacketExecution.DUTQueuePacketExecution.execute_nonempty_samples_packet_inputs choices initial_inputs initial k sample samples final Initialize Run.
 rewrite Root in Root2. have Equal:=Some_inj Root2. subst state2.
 exists last,state,origins,slot. split; first exact Root.
 split; first exact History. split; first exact Bound.
 intros field Field.
 have Member:=field_member field Field.
 rewrite (Inputs field Member) (Corr slot field Bound Field).
 unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value. exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Print Assumptions execute_nonempty_samples_issue_origin.
End DUTQueuePacketOriginIssue.
