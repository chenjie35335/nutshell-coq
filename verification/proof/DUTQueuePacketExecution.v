From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueuePacketInitial LoExecuteSamplesInversion.
Module DUTQueuePacketExecution.
Definition packet_inputs (store:Store.t) slot : Prop :=
 slot < 4 /\ Store.acc (312%num) store=from_nat 2 slot /\
 forall field, List.In field DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.fields ->
 Store.acc (DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input field) store=
 LoCircuit.LoCircuit.fit (Fuint (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.width field))
 (Store.acc (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.source field slot) store).
Lemma execute_tail_packet choices samples :
 forall k previous inputs states final slot
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states),
 packet_inputs (ActualRegisterLane.ActualRegisterLane.lane_store view) slot ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k.+1 [::NutCoreModel.lo_module_0] (0%num) samples states=Some final ->
 exists state final_slot, LoCircuit.LoCircuit.state_at [::] final=Some state /\
 packet_inputs (LoCircuit.LoCircuit.current_values state) final_slot.
Proof.
 induction samples as [|sample samples IH].
 - intros k previous inputs states final slot view Packet Run.
   cbn [LoFormalCircuit.LoFormalCircuit.execute_samples] in Run. inversion Run; subst final.
   exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view),slot.
   exact (conj (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) Packet).
 - intros k previous inputs states final slot view Packet Run.
   have [next [Evaluation Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv
    choices k.+1 [::NutCoreModel.lo_module_0] (0%num) sample samples states final Run.
   have [after _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view
    choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) states sample next Evaluation.
   have [next_slot [Bound [Encoding Values]]]:=DUTQueuePacketIssue.DUTQueuePacketIssue.actual_packet_inputs
    choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1)
    previous inputs states sample next view after.
   exact (IH k.+1 states sample next final next_slot after (conj Bound (conj Encoding Values)) Tail).
Qed.
Theorem execute_nonempty_samples_packet_inputs choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists state slot, LoCircuit.LoCircuit.state_at [::] final=Some state /\
 packet_inputs (LoCircuit.LoCircuit.current_values state) slot.
Proof.
 intros Initialize Run.
 have [states [Evaluation Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv
    choices k [::NutCoreModel.lo_module_0] (0%num) sample samples initial final Run.
 have [view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view
    choices (LoFormalExpr.LoFormalExpr.Cycle k) initial sample states Evaluation.
 have Encoding:=DUTQueuePacketInitial.DUTQueuePacketInitial.first_tail_zero
    choices initial_inputs initial (LoFormalExpr.LoFormalExpr.Cycle k) sample states view Initialize.
 have Values:=DUTQueuePacketInitial.DUTQueuePacketInitial.first_packet_inputs
    choices initial_inputs initial (LoFormalExpr.LoFormalExpr.Cycle k) sample states view Initialize.
 exact (execute_tail_packet choices samples k initial sample states final 0 view
    (conj (erefl true) (conj Encoding Values)) Tail).
Qed.
Print Assumptions execute_tail_packet.
Print Assumptions execute_nonempty_samples_packet_inputs.
End DUTQueuePacketExecution.
