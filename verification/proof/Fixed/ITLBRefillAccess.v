From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets.
Module ITLBRefillAccess.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition guard_body_0 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (6000%num))).
Lemma guard_member_0:List.In (@Snode VarOrder.T 6719%num guard_body_0)ITLBFlagTypes.ITLBFlagTypes.nodes.
Proof. unfold guard_body_0,ITLBFlagTypes.ITLBFlagTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma guard_checked_0:ITLBTypeQuery.ITLBTypeQuery.checked 6719%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Definition guard_body_1 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (6000%num))).
Lemma guard_member_1:List.In (@Snode VarOrder.T 6744%num guard_body_1)ITLBFlagTypes.ITLBFlagTypes.nodes.
Proof. unfold guard_body_1,ITLBFlagTypes.ITLBFlagTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma guard_checked_1:ITLBTypeQuery.ITLBTypeQuery.checked 6744%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Definition guard_body_2 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (6000%num))).
Lemma guard_member_2:List.In (@Snode VarOrder.T 6761%num guard_body_2)ITLBFlagTypes.ITLBFlagTypes.nodes.
Proof. unfold guard_body_2,ITLBFlagTypes.ITLBFlagTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma guard_checked_2:ITLBTypeQuery.ITLBTypeQuery.checked 6761%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Definition guard_body_3 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5784%num)) (@Eref VarOrder.T (5749%num))).
Lemma guard_member_3:List.In (@Snode VarOrder.T 6796%num guard_body_3)ITLBFlagTypes.ITLBFlagTypes.nodes.
Proof. unfold guard_body_3,ITLBFlagTypes.ITLBFlagTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma guard_checked_3:ITLBTypeQuery.ITLBTypeQuery.checked 6796%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Definition guard_body_4 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (6924%num)) (@Eref VarOrder.T (6923%num))).
Lemma guard_member_4:List.In (@Snode VarOrder.T 6814%num guard_body_4)ITLBFlagTypes.ITLBFlagTypes.nodes.
Proof. unfold guard_body_4,ITLBFlagTypes.ITLBFlagTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma guard_checked_4:ITLBTypeQuery.ITLBTypeQuery.checked 6814%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Definition guard_body_5 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (5998%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Lemma guard_member_5:List.In (@Snode VarOrder.T 6823%num guard_body_5)ITLBFlagTypes.ITLBFlagTypes.nodes.
Proof. unfold guard_body_5,ITLBFlagTypes.ITLBFlagTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma guard_checked_5:ITLBTypeQuery.ITLBTypeQuery.checked 6823%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Definition guard_body_6 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (6843%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Lemma guard_member_6:List.In (@Snode VarOrder.T 6840%num guard_body_6)ITLBFlagTypes.ITLBFlagTypes.nodes.
Proof. unfold guard_body_6,ITLBFlagTypes.ITLBFlagTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma guard_checked_6:ITLBTypeQuery.ITLBTypeQuery.checked 6840%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Definition guard_body_7 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5988%num)) (@Eref VarOrder.T (5746%num))).
Lemma guard_member_7:List.In (@Snode VarOrder.T 6707%num guard_body_7)ITLBFlagTypes.ITLBFlagTypes.nodes.
Proof. unfold guard_body_7,ITLBFlagTypes.ITLBFlagTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma guard_checked_7:ITLBTypeQuery.ITLBTypeQuery.checked 6707%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma leaf_checked:ITLBTypeQuery.ITLBTypeQuery.checked 6836%num(Fuint 8)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma source_prefix word : nth false word 6=true ->
 exists a b c d e f rest,word=ITLBRefillPairCone.ITLBRefillPairCone.source_word a b c d e f rest.
Proof.
 destruct word as [|a [|b [|c [|d [|e [|f [|g rest]]]]]]]; simpl; try(intros H; discriminate H).
 intros H. subst g. exists a,b,c,d,e,f,rest. reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma capture_bit {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) id body :
 List.In (@Snode VarOrder.T id body)ITLBFlagTypes.ITLBFlagTypes.nodes ->
 ITLBTypeQuery.ITLBTypeQuery.checked id(Fuint 1)=true ->
 exists b,Store.acc id(lane_store view)=[::b].
Proof.
 move=> Member Checked.
 have Typ:=ITLBTypeQuery.ITLBTypeQuery.typed (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)id(Fuint 1)Checked.
 exact(ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view id body
 (snode_is_pending _ _ _ (ITLBFlagTypes.ITLBFlagTypes.member _ Member))Typ).
Qed.
Lemma member st : List.In st ITLBRefillPairCone.ITLBRefillPairCone.nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -ITLBRefillPairCone.ITLBRefillPairCone.selected.
 apply(selected_nth_member (@Sskip VarOrder.T) _ ITLBRefillPairCone.ITLBRefillPairCone.positions).
 move=> i M. exact(N.all_list_member _ _ _ _ ITLBRefillPairCone.ITLBRefillPairCone.bounds M).
Qed.
Lemma equations {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](view_types view)(lane_store view))ITLBRefillPairCone.ITLBRefillPairCone.nodes.
Proof.
 apply List.Forall_forall. move=> st M.
 have Tag:=N.all_list_member _ _ _ _ ITLBRefillPairCone.ITLBRefillPairCone.tags M.
 have Present:=member st M. destruct st; try discriminate Tag.
 apply view_nodes. exact(snode_is_pending _ _ _ Present).
Qed.
Theorem accessed choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero(Store.acc 6710%num(lane_store view))=false -> nth false(Store.acc 6690%num(lane_store view))6=true.
Proof.
 move=> Init Trace Live. have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have[s0 W0]:=capture_bit view 6719%num guard_body_0 guard_member_0 guard_checked_0.
 have[s1 W1]:=capture_bit view 6744%num guard_body_1 guard_member_1 guard_checked_1.
 have[s2 W2]:=capture_bit view 6761%num guard_body_2 guard_member_2 guard_checked_2.
 have[s3 W3]:=capture_bit view 6796%num guard_body_3 guard_member_3 guard_checked_3.
 have[s4 W4]:=capture_bit view 6814%num guard_body_4 guard_member_4 guard_checked_4.
 have[s5 W5]:=capture_bit view 6823%num guard_body_5 guard_member_5 guard_checked_5.
 have[s6 W6]:=capture_bit view 6840%num guard_body_6 guard_member_6 guard_checked_6.
 have[s7 W7]:=capture_bit view 6707%num guard_body_7 guard_member_7 guard_checked_7.
 have LeafAccess:=ITLBMissRefillLeaf.ITLBMissRefillLeaf.accessed choices init start xs phase previous sample states view Init Trace.
 have[a[b[c[d[e[f[rest Leaf]]]]]]]:=source_prefix _ LeafAccess.
 have LeafType:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 6836%num(Fuint 8)leaf_checked.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(view_types view)(lane_store view)
 (ITLBRefillPairCone.ITLBRefillPairCone.frontier a b c d e f rest s0 s1 s2 s3 s4 s5 s6 s7).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,ITLBRefillPairCone.ITLBRefillPairCone.frontier.
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6719%num(Fuint 1)guard_checked_0)W0).
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6744%num(Fuint 1)guard_checked_1)W1).
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6761%num(Fuint 1)guard_checked_2)W2).
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6796%num(Fuint 1)guard_checked_3)W3).
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6814%num(Fuint 1)guard_checked_4)W4).
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6823%num(Fuint 1)guard_checked_5)W5).
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6840%num(Fuint 1)guard_checked_6)W6).
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6707%num(Fuint 1)guard_checked_7)W7).
   constructor; last constructor. exact(conj LeafType Leaf). }
 exact(ValueFlowBitTargets.ValueFlowBitTargets.checked_nonzero_bit_sound _ _ _ _ _ choices phase [::]
 (view_types view)(lane_store view) Front (equations view)
 (ITLBRefillPairCone.ITLBRefillPairCone.certificate a b c d e f rest s0 s1 s2 s3 s4 s5 s6 s7)Live).
Qed.
Print Assumptions accessed.
End ITLBRefillAccess.
