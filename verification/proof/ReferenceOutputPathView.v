From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView
 LoSelectedPath LoSelectedPathFacts ReferenceADDOutputPath ReferenceOutputPathMembership.
Module EV := ActualFlatEdgeView.ActualFlatEdgeView.
Local Opaque lo_module_0_stmts EV.C.pending EV.C.reg_ids.
Theorem reference_output_path_view_equations choices phase previous sample states
 (view : EV.edge_view choices phase previous sample states) :
 List.Forall (selected_edge_equation choices phase [::]
 (@EV.view_types choices phase previous sample states view)
 (EV.C.current_values (@EV.view_state choices phase previous sample states view))) reference_add_output_edges.
Proof.
 apply List.Forall_forall. move=> edge Member.
 have Pending := reference_output_edge_pending edge Member.
 destruct edge as [sink source|sink source|sink cond lhs rhs selected];
 cbn [selected_edge_equation edge_statement] in Pending |- *.
 - exact (@EV.view_nodes choices phase previous sample states view _ _ Pending).
 - exact (@EV.view_connections choices phase previous sample states view _ _ Pending).
 - exact (@EV.view_nodes choices phase previous sample states view _ _ Pending).
Qed.
Print Assumptions reference_output_path_view_equations.
