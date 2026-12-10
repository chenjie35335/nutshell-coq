From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates ActualRegisterLane MscratchWriteOwnerSignal DUTQueueOutputValidCanonical.
Module DUTQueueIssueNonempty.
Definition positions := [::56350;16264;16265;16580;55995].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_56350;lo_module_0_stmt_16264;lo_module_0_stmt_16265;lo_module_0_stmt_16580;lo_module_0_stmt_55995].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_filters : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have /andP[Bound Has]:=OX_N.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma statement_pending st : List.In st statements -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. have Full:=member st Member.
 have Kept:=OX_N.all_list_member _ _ _ _ pending_filters Member.
 unfold OX_C.pending. apply List.filter_In. split; [exact Full|exact Kept].
Qed.
Print Assumptions statement_pending.
Ltac pending := apply statement_pending; cbn [statements List.In]; tauto.
Theorem empty_disables_issue {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (1296%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Empty.
 have Z0:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view (8143%num) (1296%num) ltac:(pending) Empty.
 have Z1:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (46189%num) (8143%num) (46190%num) ltac:(pending) Z0.
 have Z2:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (46008%num) (46189%num) (46188%num) ltac:(pending) Z1.
 have Z3:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view (8379%num) (46008%num) ltac:(pending) Z2.
 exact (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (8324%num) (8379%num) (8030%num) ltac:(pending) Z3).
Qed.
Theorem issue_distinct_pointers {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (facts:DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts (ActualRegisterLane.ActualRegisterLane.lane_store view)) :
 is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) !=
 to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))=true.
Proof.
 move=> Issue.
 have [Valid _]:=DUTQueueOutputValidCanonical.DUTQueueOutputValidCanonical.actual_valids _ _ _ _ _ view facts.
 case Different: (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) !=
 to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))); first reflexivity.
 have Empty : is_zero (Store.acc (1296%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Valid Different. reflexivity. }
 have Impossible:=empty_disables_issue view Empty. rewrite Issue in Impossible. discriminate.
Qed.
Print Assumptions empty_disables_issue.
Print Assumptions issue_distinct_pointers.
End DUTQueueIssueNonempty.
