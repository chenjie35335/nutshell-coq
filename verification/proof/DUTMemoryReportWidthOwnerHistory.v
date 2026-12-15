From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel DUTMemoryReportWidthOwnerStep DUTMemoryReportWidthEdge LoInitialRegisterSnapshot.
Module DUTMemoryReportWidthOwnerHistory.







Inductive history (choices:firrtl.LoFormalExpr.LoFormalExpr.invalid_choices) : nat -> firrtl.LoCircuit.LoCircuit.circuit_state -> NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.owner -> Prop :=
| history_initial : forall inputs initial,
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true=Some initial ->
 history choices 0 initial None
| history_step : forall k previous entry inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states),
 history choices k previous entry ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) 1 [::lo_module_0] (0%num) [::] previous inputs false=Some states ->
 history choices k.+1 states (NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.advance k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) entry).
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem history_width choices k states entry :
 history choices k states entry ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\
 NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.correspondence (Store.acc (5%num)(firrtl.LoCircuit.LoCircuit.next_registers state)) entry.
Proof.
 move=> History.
 induction History as [inputs initial Init | k previous entry inputs states view History IH Run].
 - have [state [ports [statements [store [Root Rest]]]]]:=
   LoInitialRegisterSnapshot.LoInitialRegisterSnapshot.successful_initial_registers choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs initial Init.
   exists state. split; first exact Root.
   unfold NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.correspondence. move=> id write source Impossible. discriminate Impossible.
 - destruct IH as [old [Root Old]].
   have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width) (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.width NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width) (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.clock NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
   (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_prefix NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width) (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_suffix NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width) old Root (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_split NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
   (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_after NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width) (DUTMemoryReportWidthEdge.DUTMemoryReportWidthEdge.pending_frame NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width).
   change (Store.acc (5%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc (5%num)(firrtl.LoCircuit.LoCircuit.next_registers old)) in Carry.
   have Current:NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.correspondence (Store.acc (5%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) entry.
   { rewrite Carry. exact Old. }
   exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   exact (NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.next_owner_width view k entry Current).
Qed.
Print Assumptions history_width.
End DUTMemoryReportWidthOwnerHistory.
