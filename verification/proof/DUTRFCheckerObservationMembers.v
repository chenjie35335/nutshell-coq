From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion LoSelectedPath DUTRFCheckerObservationBindings.
Module DUTRFCheckerObservationMembers.

Lemma pending_filter : all (fun i => all x0_pending_filter (map edge_statement (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.path i))) NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.indices=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma paths_in_model :
 List.Forall (fun row => List.Forall (fun st => List.In st lo_module_0_stmts) row)
 (map (fun i => map edge_statement (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.path i)) NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.indices).
Proof.
 rewrite NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.actual_paths.
 apply List.Forall_forall. move=> row Member.
 apply List.in_map_iff in Member as [positions [Equal Member]]. subst row.
 have Valid:=OX_N.all_list_member _ _ _ _ NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.actual_positions_valid Member.
 apply List.Forall_forall. move=> st Statement.
 apply List.in_map_iff in Statement as [position [Equal Position]]. subst st.
 have Good:=OX_N.all_list_member _ _ _ _ Valid Position.
 move/andP:Good=>[Bound Has].
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Theorem path_pending i edge : List.In i NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.indices -> List.In edge (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.path i) ->
 List.In (edge_statement edge) (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Index Edge.
 have Row : List.In (map edge_statement (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.path i)) (map (fun i => map edge_statement (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.path i)) NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.indices).
 { exact (List.in_map _ _ _ Index). }
 have Actual:= (proj1 (List.Forall_forall _ _) paths_in_model) _ Row.
 have Statement : List.In (edge_statement edge) (map edge_statement (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.path i)).
 { exact (List.in_map _ _ _ Edge). }
 have Full := (proj1 (List.Forall_forall _ _) Actual) _ Statement.
 have Filter:=OX_N.all_list_member _ _ _ _ pending_filter Index.
 have Kept:=OX_N.all_list_member _ _ _ _ Filter Statement.
 unfold OX_C.pending. apply List.filter_In. split; [exact Full|exact Kept].
Qed.
Print Assumptions path_pending.
End DUTRFCheckerObservationMembers.
