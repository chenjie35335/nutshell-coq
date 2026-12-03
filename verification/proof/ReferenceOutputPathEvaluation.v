From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView
 LoSelectedPath LoSelectedPathFacts ReferenceADDOutputPath ReferenceOutputPathMembership.
Module EV := ActualFlatEdgeView.ActualFlatEdgeView.
Local Opaque lo_module_0_stmts EV.C.pending EV.C.reg_ids.
Theorem reference_output_path_evaluation choices phase previous sample states :
 EV.R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 exists state types, EV.C.state_at [::] states = Some state /\
 List.Forall (selected_edge_equation choices phase [::] types (EV.C.current_values state)) reference_add_output_edges.
Proof.
 move=> Run.
 have [view _] := EV.successful_edge_view choices phase previous sample states Run.
 exists (@EV.view_state choices phase previous sample states view),
 (@EV.view_types choices phase previous sample states view).
 split; first exact (@EV.view_root choices phase previous sample states view).
 apply List.Forall_forall. move=> edge Member.
 have Pending := reference_output_edge_pending edge Member.
 destruct edge as [sink source|sink source|sink cond lhs rhs selected];
 cbn [selected_edge_equation edge_statement] in Pending |- *.
 - exact (@EV.view_nodes choices phase previous sample states view _ _ Pending).
 - exact (@EV.view_connections choices phase previous sample states view _ _ Pending).
 - exact (@EV.view_nodes choices phase previous sample states view _ _ Pending).
Qed.
Print Assumptions reference_output_path_evaluation.
