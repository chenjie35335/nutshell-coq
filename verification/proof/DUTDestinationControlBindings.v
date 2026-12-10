From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates DUTDestinationControlMath .
Module DUTDestinationControlBindings.
Definition positions (second:bool) := if second then [::12912;12913;12905;12914] else [::11365;11366;11358;11367].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows second : DUTDestinationControlMath.DUTDestinationControlMath.nodes second=map source_at (positions second).
Proof. destruct second; vm_compute; reflexivity. Qed.
Lemma positions_valid second : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) (positions second)=true.
Proof. destruct second; vm_compute; reflexivity. Qed.
Lemma nodes_are_nodes second : all (fun st=>match st with Snode _ _=>true|_=>false end) (DUTDestinationControlMath.DUTDestinationControlMath.nodes second)=true.
Proof. destruct second; reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids.
Lemma member second st : List.In st (DUTDestinationControlMath.DUTDestinationControlMath.nodes second) -> List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have /andP[Bound Has]:=OX_N.all_list_member _ _ _ _ (positions_valid second) Member.
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma actual_equations choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (DUTDestinationControlMath.DUTDestinationControlMath.nodes second).
Proof.
 apply List.Forall_forall. move=> st Member.
 have Node:=OX_N.all_list_member _ _ _ _ (nodes_are_nodes second) Member.
 destruct st; try discriminate.
 apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes.
 apply OriginalALUAssertion.snode_is_pending. exact (member second _ Member).
Qed.
Print Assumptions actual_equations.
Theorem actual_control_value choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 second tag compressed rvc standard identifier typ word :
 tag < 16 -> size rvc=5 -> size standard=5 ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))
 (DUTDestinationControlMath.DUTDestinationControlMath.frontier second tag compressed rvc standard) ->
 List.In (identifier,(typ,word)) (DUTDestinationControlMath.DUTDestinationControlMath.targets second tag compressed rvc standard) ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ /\
 Store.acc identifier (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=word.
Proof.
 move=> Tag RVC Standard Frontier Member.
 exact (DUTDestinationControlMath.DUTDestinationControlMath.control_value choices phase [::] _ _ second tag compressed rvc standard identifier typ word
 Tag RVC Standard Frontier (actual_equations _ _ _ _ _ view second) Member).
Qed.
Print Assumptions actual_control_value.
End DUTDestinationControlBindings.
