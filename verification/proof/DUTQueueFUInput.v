From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueueFUIssue DUTQueueFUInputBindings.
Module DUTQueueFUInput.
Lemma function_input {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8337%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (8101%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - apply (DUTQueueFUInputBindings.DUTQueueFUInputBindings.statement_pending 0).
   + cbn [DUTQueueFUSelectionBindings.DUTQueueFUSelectionBindings.fields iota List.In];tauto.
   + cbn [DUTQueueFUInputBindings.DUTQueueFUInputBindings.statements List.In]. left. reflexivity.
 - apply DUTQueueFUInputBindings.DUTQueueFUInputBindings.field_type.
   vm_compute. tauto.
Qed.
Theorem selected_function_input {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) slot :
 slot < 4 -> Store.acc (312%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 slot ->
 Store.acc (8337%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 3)
 (Store.acc (DUTQueueFUSelectionBindings.DUTQueueFUSelectionBindings.source 0 slot)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Bound Index.
 have Member : List.In 0 DUTQueueFUSelectionBindings.DUTQueueFUSelectionBindings.fields.
 { cbn [DUTQueueFUSelectionBindings.DUTQueueFUSelectionBindings.fields iota List.In]; tauto. }
 have Selected:=DUTQueueFUIssue.DUTQueueFUIssue.selected_issue_field view 0 slot Member Bound Index.
 change (Store.acc (8101%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (DUTQueueFUSelectionBindings.DUTQueueFUSelectionBindings.source 0 slot)
 (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Selected.
 rewrite function_input Selected.
 exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Print Assumptions selected_function_input.
End DUTQueueFUInput.
