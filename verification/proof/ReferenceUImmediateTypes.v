From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFActiveEffect ReferenceBitwiseGuardExclusion.
Module ReferenceUImmediateTypes.
Definition positions:seq(nat*nat):=[::(196,39);(196,42);(196,43);(196,44);(196,45);(196,46);(196,47);(196,48);(196,49);(196,50);(196,51);(196,52);(196,53);(196,54);(196,55);(196,56)].
Definition nodes:=map reference_type_position_statement positions.
Lemma positions_valid:all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags:all reference_type_is_node nodes=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets20:seq VarOrder.T:=[::39530%num;39531%num;39529%num;39528%num;39527%num;39522%num].
Lemma types20:check_type_targets targets20(Fuint 20)(propagate_node_types nodes(frontier_type_table[::]))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_type20 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets20 -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 20.
Proof.
 intro Member. apply(checked_type_targets_sound[::] nodes targets20(Fuint 20)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - apply(formal_node_equations_give_type_equations choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)nodes).
   apply List.Forall_forall. intros st InNodes. have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags InNodes.
   have Position:=InNodes. unfold nodes in Position. apply List.in_map_iff in Position as[position[Same InPositions]].
   have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid InPositions.
   have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member position Valid. rewrite Same in Actual.
   destruct st;try discriminate Tag. apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply type_source_snode_pending. exact Actual.
 - exact types20.
 - exact Member.
Qed.
Definition targets32:seq VarOrder.T:=[::39518%num;39519%num;39523%num;39524%num].
Lemma types32:check_type_targets targets32(Fuint 32)(propagate_node_types nodes(frontier_type_table[::]))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_type32 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets32 -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 intro Member. apply(checked_type_targets_sound[::] nodes targets32(Fuint 32)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - apply(formal_node_equations_give_type_equations choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)nodes).
   apply List.Forall_forall. intros st InNodes. have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags InNodes.
   have Position:=InNodes. unfold nodes in Position. apply List.in_map_iff in Position as[position[Same InPositions]].
   have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid InPositions.
   have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member position Valid. rewrite Same in Actual.
   destruct st;try discriminate Tag. apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply type_source_snode_pending. exact Actual.
 - exact types32.
 - exact Member.
Qed.
End ReferenceUImmediateTypes.
