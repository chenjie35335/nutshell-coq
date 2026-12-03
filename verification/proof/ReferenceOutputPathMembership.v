From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership
 LoSelectedPath ReferenceADDOutputPath.
Lemma reference_output_positions_bounded :
 all (fun i => i < size lo_module_0_stmts) reference_add_output_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_output_pending_filter :
 all x0_pending_filter (map edge_statement reference_add_output_edges) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma reference_output_edge_pending edge :
 List.In edge reference_add_output_edges ->
 List.In (edge_statement edge) (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member.
 have Mapped : List.In (edge_statement edge) (map edge_statement reference_add_output_edges).
 { exact (List.in_map edge_statement _ _ Member). }
 have Actual : List.In (edge_statement edge) lo_module_0_stmts.
 { rewrite reference_add_output_actual_ast in Mapped.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts reference_add_output_positions).
   - move=> i Position. exact (OX_N.all_list_member _ _ _ _ reference_output_positions_bounded Position).
   - exact Mapped. }
 unfold OX_C.pending. apply List.filter_In. split; first exact Actual.
 exact (OX_N.all_list_member _ _ _ _ reference_output_pending_filter Mapped).
Qed.
Print Assumptions reference_output_edge_pending.
