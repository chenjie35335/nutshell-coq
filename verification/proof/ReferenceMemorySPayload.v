From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts LoTypedNodeWidth.
From NutProof Require ReferenceMemorySImmediateTypes ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves ImmediatePayloadNodeSemantics ImmediateExtensionSemantics.
Module ReferenceMemorySPayload.







Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Lemma high_field:
 is_zero(Store.acc 28098%num store)=false ->is_zero(Store.acc 9772%num store)=false ->
 Store.acc 39697%num store=extract 31 25(Store.acc 14936%num store).
Proof.
 move=>Active Valid.
 have Alias:=NutProof.ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(194,33)39697%num 39759%num 7 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node7 view 39759%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets7 List.In];tauto)).
 have Gate:=NutProof.ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(194,32)39759%num 39760%num 7 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node7 view 39760%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets7 List.In];tauto))Valid.
 have Selected:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(194,31)39760%num 28098%num 39762%num 39761%num 7 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node7 view 39762%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets7 List.In];tauto))(NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node7 view 39761%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets7 List.In];tauto))Active.
 rewrite Alias Gate Selected !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39762%num 14936%num 31 25(194,24)Logic.eq_refl Logic.eq_refl).
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 25 _).
Qed.
Lemma low_field:
 is_zero(Store.acc 28098%num store)=false ->is_zero(Store.acc 9772%num store)=false ->
 Store.acc 39696%num store=extract 11 7(Store.acc 14936%num store).
Proof.
 move=>Active Valid.
 have Alias:=NutProof.ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(194,51)39696%num 39746%num 5 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node5 view 39746%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets5 List.In];tauto)).
 have Gate:=NutProof.ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(194,50)39746%num 39747%num 5 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node5 view 39747%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets5 List.In];tauto))Valid.
 have Selected:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(194,49)39747%num 28098%num 39749%num 39748%num 5 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node5 view 39749%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets5 List.In];tauto))(NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node5 view 39748%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets5 List.In];tauto))Active.
 rewrite Alias Gate Selected !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39749%num 28343%num 11 7(194,36)Logic.eq_refl Logic.eq_refl)(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 28343%num 28344%num 11 0(194,35)Logic.eq_refl Logic.eq_refl)(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 28344%num 39758%num 14 0(194,34)Logic.eq_refl Logic.eq_refl)(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39758%num 36475%num 19 0(187,89)Logic.eq_refl Logic.eq_refl)(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36475%num 14936%num 24 0(187,88)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl)(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl)(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl)(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Lemma payload_width:size(Store.acc 39742%num store) = 12.
Proof.
 have Eq:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,52)39742%num _ Logic.eq_refl Logic.eq_refl.
 exact(typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 39742%num _ 12 Eq(NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node12 view 39742%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets12 List.In];tauto))).
Qed.
Lemma payload:
 is_zero(Store.acc 28098%num store)=false ->is_zero(Store.acc 9772%num store)=false ->
 Store.acc 39742%num store=(extract 11 7(Store.acc 14936%num store))++(extract 31 25(Store.acc 14936%num store)).
Proof.
 move=>Active Valid.
 have High:=high_field Active Valid. have Low:=low_field Active Valid.
 have HW:size(Store.acc 39697%num store)=7 by rewrite High size_extract.
 have LW:size(Store.acc 39696%num store)=5 by rewrite Low size_extract.
 have Eq:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,52)39742%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 39742%num(@Eref VarOrder.T 39697%num)(@Eref VarOrder.T 39696%num)7 5 _ _ Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node7 view 39697%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets7 List.In];tauto))(NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node5 view 39696%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets5 List.In];tauto))Logic.eq_refl Logic.eq_refl HW LW Eq.
 by rewrite Cat !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref High Low.
Qed.
Lemma leaf_39412 : Store.acc 39412%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39742%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (194,55) 39743%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 39743%num 39744%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 39743%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39744%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.node12 view 39742%num ltac:(cbn[NutProof.ReferenceMemorySImmediateTypes.ReferenceMemorySImmediateTypes.targets12 List.In];tauto).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (194,56) 39412%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39412%num (@Eref VarOrder.T 39743%num)(@Eref VarOrder.T 39742%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth (payload_width) EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39744%num 39745%num 0 0 (194,54) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39745%num 39742%num 11 11 (194,53) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ (payload_width)).
Qed.
End Actual.
Print Assumptions payload.
Print Assumptions leaf_39412.
End ReferenceMemorySPayload.
