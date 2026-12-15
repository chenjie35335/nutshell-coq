From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require DUTBitwiseFunctionSelection ReferenceBitwiseImmediateBindings ReferenceBitwiseImmediatePaths ReferenceImmediateMuxSemantics ReferenceBitwiseImmediateI ReferenceJALGuardExclusion ReferenceJALInstructionFields ReferenceRFStandardSourceLeaves ReferenceJALImmediateEven ReferenceBranchPayloadSlices DUTImmediatePayloadFormats ImmediatePayloadNodeSemantics ImmediateExtensionSemantics.
Module ReferenceJALImmediateValue.





Definition extra_fields:seq(VarOrder.T*fgtyp):=[::(39656%num,Fuint 1);(39654%num,Fuint 1);(39555%num,Fuint 1);(39554%num,Fuint 1);(39553%num,Fuint 1);(39548%num,Fuint 1);(39551%num,Fuint 8);(39550%num,Fuint 8);(39549%num,Fuint 8);(39547%num,Fuint 8);(39546%num,Fuint 9);(39539%num,Fuint 10);(39543%num,Fuint 10);(39542%num,Fuint 10);(39541%num,Fuint 10);(39540%num,Fuint 10);(39538%num,Fuint 11);(39534%num,Fuint 21);(39535%num,Fuint 43);(39468%num,Fuint 64);(39545%num,Fuint 1)].
Lemma types_certificate:all(fun item=>check_type_targets[::item.1]item.2(propagate_node_types ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.nodes(frontier_type_table[::])))extra_fields=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.


Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma extra_type id typ:List.In(id,typ)extra_fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. apply(checked_type_targets_sound[::] ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.nodes[::id]typ(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - apply(formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.nodes).
   apply List.Forall_forall. move=>st InNodes.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.tags InNodes.
   have Position:=InNodes. unfold ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.nodes in Position. apply List.in_map_iff in Position as[position[Same InPositions]].
   have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.positions_valid InPositions.
   have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member position Valid. rewrite Same in Actual.
   destruct st;try discriminate Tag. apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply type_source_snode_pending. exact Actual.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ types_certificate Member).
 - left;reflexivity.
Qed.
Lemma value_39544: Store.acc 39544%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 31)(extract 30 0(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,52)39544%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39552: Store.acc 39552%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 21)(extract 20 0(Store.acc 39544%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,53)39552%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39656: Store.acc 39656%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 20 20(Store.acc 39552%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,54)39656%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39654: Store.acc 39654%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 1 else Store.acc 39656%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,55)39654%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39656:TE.vtyp 39656%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39656 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39555: Store.acc 39555%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 31 31(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,16)39555%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39554: Store.acc 39554%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 1 else Store.acc 39555%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,17)39554%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39555:TE.vtyp 39555%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39555 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39553: Store.acc 39553%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 1 else Store.acc 39554%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,18)39553%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39554:TE.vtyp 39554%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39554 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39548: Store.acc 39548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 39553%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,19)39548%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39553:TE.vtyp 39553%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39553 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_34863: Store.acc 34863%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 20)(extract 19 0(Store.acc 39552%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,20)34863%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39551: Store.acc 39551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 8)(extract 19 12(Store.acc 34863%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,21)39551%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39550: Store.acc 39550%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 8)(if is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 8 else Store.acc 39551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,22)39550%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39551:TE.vtyp 39551%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39551 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39549: Store.acc 39549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 8)(if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 8 else Store.acc 39550%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,23)39549%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39550:TE.vtyp 39550%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39550 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39547: Store.acc 39547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 8)(Store.acc 39549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,24)39547%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39549:TE.vtyp 39549%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39549 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39546: Store.acc 39546%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 9)(cat(Store.acc 39547%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 39548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,25)39546%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39548:TE.vtyp 39548%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39548 in Value.
 have T39547:TE.vtyp 39547%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39547 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39539: Store.acc 39539%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 10)(cat(Store.acc 39545%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 39546%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,26)39539%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39546:TE.vtyp 39546%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 9 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39546 in Value.
 have T39545:TE.vtyp 39545%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39545 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39543: Store.acc 39543%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 10)(extract 30 21(Store.acc 39544%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,27)39543%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39542: Store.acc 39542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 10)(if is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 10 else Store.acc 39543%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,28)39542%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39543:TE.vtyp 39543%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 10 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39543 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39541: Store.acc 39541%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 10)(if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 10 else Store.acc 39542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,29)39541%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39542:TE.vtyp 39542%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 10 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39542 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39540: Store.acc 39540%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 10)(Store.acc 39541%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,30)39540%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39541:TE.vtyp 39541%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 10 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39541 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39538: Store.acc 39538%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 11)(cat[::false](Store.acc 39540%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,31)39538%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39540:TE.vtyp 39540%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 10 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39540 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39534: Store.acc 39534%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 21)(cat(Store.acc 39538%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 39539%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,32)39534%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39539:TE.vtyp 39539%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 10 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39539 in Value.
 have T39538:TE.vtyp 39538%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 11 by apply extra_type;cbn[extra_fields List.In];tauto.
 rewrite T39538 in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma low_extract_same h l word:low(h-l+1)(extract h l word)=extract h l word.
Proof. rewrite -(size_extract h l word)low_size. reflexivity. Qed.
Theorem selected_payload:is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39534%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j_payload(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have Valid:=ReferenceJALInstructionFields.ReferenceJALInstructionFields.valid_instruction view Selected.
 have Z32743:=ReferenceJALImmediateEven.ReferenceJALImmediateEven.excluded_zero view 32743%num Selected Logic.eq_refl Logic.eq_refl.
 have Z32768:=ReferenceJALImmediateEven.ReferenceJALImmediateEven.excluded_zero view 32768%num Selected Logic.eq_refl Logic.eq_refl.
 have Z32793:=ReferenceJALImmediateEven.ReferenceJALImmediateEven.excluded_zero view 32793%num Selected Logic.eq_refl Logic.eq_refl.
 have Z32818:=ReferenceJALImmediateEven.ReferenceJALImmediateEven.excluded_zero view 32818%num Selected Logic.eq_refl Logic.eq_refl.
 have Z32843:=ReferenceJALImmediateEven.ReferenceJALImmediateEven.excluded_zero view 32843%num Selected Logic.eq_refl Logic.eq_refl.
 have Z32868:=ReferenceJALImmediateEven.ReferenceJALImmediateEven.excluded_zero view 32868%num Selected Logic.eq_refl Logic.eq_refl.
 rewrite value_39534 value_39538 value_39540 value_39541 value_39542 Valid Selected value_39543 value_39544
 value_39539 value_39546 value_39547 value_39549 value_39550 Valid Selected value_39551 value_34863 value_39552 value_39544
 value_39548 value_39553 value_39554 Valid Selected value_39555.
 rewrite (ReferenceBranchPayloadSlices.ReferenceBranchPayloadSlices.value_39545 view)
 (ReferenceBranchPayloadSlices.ReferenceBranchPayloadSlices.value_39642 view)
 (ReferenceBranchPayloadSlices.ReferenceBranchPayloadSlices.value_39643 view)
 (ReferenceBranchPayloadSlices.ReferenceBranchPayloadSlices.value_39644 view)
 (ReferenceBranchPayloadSlices.ReferenceBranchPayloadSlices.value_39646 view)
 (ReferenceBranchPayloadSlices.ReferenceBranchPayloadSlices.value_39648 view)
 (ReferenceBranchPayloadSlices.ReferenceBranchPayloadSlices.value_39650 view)
 (ReferenceBranchPayloadSlices.ReferenceBranchPayloadSlices.value_39652 view) Valid Z32743 Z32768 Z32793 Z32818 Z32843 Z32868 value_39654 Selected value_39656 value_39552 value_39544.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low;try reflexivity.
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j_payload.
 rewrite !(low_low _ (leqnn _)) ?low_extract_same.
 rewrite !(low_extract_same 30 21 _) !(low_extract_same 20 20 _) !(low_extract_same 19 12 _) !(low_extract_same 31 31 _).
 have Keep11:forall w,low 11([::false]++extract 30 21 w)=[::false]++extract 30 21 w.
 { move=>w. apply DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size.
   rewrite(size_cat[::false](extract 30 21 w))size_extract. reflexivity. }
 have Keep9:forall w,low 9(extract 19 12 w++extract 31 31 w)=extract 19 12 w++extract 31 31 w.
 { move=>w. apply DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size.
   rewrite(size_cat(extract 19 12 w)(extract 31 31 w))!size_extract. reflexivity. }
 have Keep10:forall w,low 10(extract 20 20 w++(extract 19 12 w++extract 31 31 w))=extract 20 20 w++(extract 19 12 w++extract 31 31 w).
 { move=>w. apply DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size.
   rewrite(size_cat(extract 20 20 w)(extract 19 12 w++extract 31 31 w))(size_cat(extract 19 12 w)(extract 31 31 w))!size_extract. reflexivity. }
 rewrite !Keep11 !Keep9 !Keep10.
 apply DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size.
 rewrite(size_cat([::false]++extract 30 21(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 20 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))++(extract 19 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))++extract 31 31(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))
 (size_cat[::false](extract 30 21(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))
 (size_cat(extract 20 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 19 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))++extract 31 31(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))
 (size_cat(extract 19 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 31 31(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))!size_extract.
 reflexivity.
Qed.
Lemma leaf_39468:Store.acc 39468%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 43(Store.acc 39534%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,35)39535%num _ Logic.eq_refl Logic.eq_refl.
 have[PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::]_ _ 39535%num 39536%num 43(nseq 43 true)(nseq 43 false)(size_nseq _ _)(size_nseq _ _)EqPad.
 have PadWidth:size(Store.acc 39535%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 43.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39536%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=extra_type 39534%num(Fuint 21)ltac:(cbn[extra_fields List.In];tauto).
 have PayloadWidth:size(Store.acc 39534%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 21 by rewrite value_39534 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,36)39468%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39468%num(@Eref VarOrder.T 39535%num)(@Eref VarOrder.T 39534%num)43 21 _ _ Logic.eq_refl Logic.eq_refl PadType PayloadType Logic.eq_refl Logic.eq_refl PadWidth PayloadWidth EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39536%num 39537%num 0 0(196,34)Logic.eq_refl Logic.eq_refl)
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39537%num 39534%num 20 20(196,33)Logic.eq_refl Logic.eq_refl).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 21 _ PayloadWidth).
Qed.
Theorem actual_immediate:is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid[_ Instruction]]:=ReferenceJALInstructionFields.ReferenceJALInstructionFields.active_instruction view Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(197,35)23896%num 39351%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39351%num Logic.eq_refl))
 (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(197,34)39351%num 39352%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39352%num Logic.eq_refl)Valid)
 (ReferenceJALImmediateEven.ReferenceJALImmediateEven.selected64 view Active) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent leaf_39468 (selected_payload Active).
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j_payload.
 rewrite Instruction !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low;try reflexivity.
 have Size:size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=64.
 { rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50201 _). }
 change(low 64(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 rewrite -Size low_size. reflexivity.
Qed.
End Actual.
Print Assumptions actual_immediate.
End ReferenceJALImmediateValue.
