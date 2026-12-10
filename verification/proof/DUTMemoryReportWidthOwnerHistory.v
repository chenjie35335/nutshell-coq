From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel DUTMemoryReportWidthOwnerStep DUTMemoryReportWidthEdge LoInitialRegisterSnapshot.
Module DUTMemoryReportWidthOwnerHistory.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module O:=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.
Module B:=DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.
Inductive history (choices:F.invalid_choices) : nat -> C.circuit_state -> O.owner -> Prop :=
| history_initial : forall inputs initial,
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true=Some initial ->
 history choices 0 initial None
| history_step : forall k previous entry inputs states
 (view:V.edge_view choices (F.Cycle k) previous inputs states),
 history choices k previous entry ->
 R.eval_module choices (F.Cycle k) 1 [::lo_module_0] (0%num) [::] previous inputs false=Some states ->
 history choices k.+1 states (O.advance k (L.lane_store view) entry).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.
Theorem history_width choices k states entry :
 history choices k states entry ->
 exists state,C.state_at [::] states=Some state /\
 O.correspondence (Store.acc (5%num)(C.next_registers state)) entry.
Proof.
 move=> History.
 induction History as [inputs initial Init | k previous entry inputs states view History IH Run].
 - have [state [ports [statements [store [Root Rest]]]]]:=
   LoInitialRegisterSnapshot.LoInitialRegisterSnapshot.successful_initial_registers choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs initial Init.
   exists state. split; first exact Root.
   unfold O.correspondence. move=> id write source Impossible. discriminate Impossible.
 - destruct IH as [old [Root Old]].
   have Carry:=L.lane_current_carry view (B.reg B.Width) (B.width B.Width) (B.clock B.Width)
   (B.decl_prefix B.Width) (B.decl_suffix B.Width) old Root (B.decl_split B.Width)
   (B.decl_after B.Width) (DUTMemoryReportWidthEdge.DUTMemoryReportWidthEdge.pending_frame B.Width).
   change (Store.acc (5%num)(L.lane_store view)=Store.acc (5%num)(C.next_registers old)) in Carry.
   have Current:O.correspondence (Store.acc (5%num)(L.lane_store view)) entry.
   { rewrite Carry. exact Old. }
   exists (V.view_state view). split; first exact (V.view_root view).
   exact (O.next_owner_width view k entry Current).
Qed.
Print Assumptions history_width.
End DUTMemoryReportWidthOwnerHistory.
