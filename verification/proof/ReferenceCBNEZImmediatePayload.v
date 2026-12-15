From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves ImmediatePayloadNodeSemantics ImmediateExtensionSemantics.
Module ReferenceCBNEZImmediatePayload.






Definition payload_39905 word:=extract 12 12 word.
Lemma width_39905 word:size(payload_39905 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39904 word:=extract 6 6 word.
Lemma width_39904 word:size(payload_39904 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39901 word:=(payload_39904 word)++(payload_39905 word).
Lemma width_39901 word:size(payload_39901 word)= 2.
Proof. unfold payload_39901. rewrite size_cat width_39905 width_39904. reflexivity. Qed.
Definition payload_39903 word:=extract 5 5 word.
Lemma width_39903 word:size(payload_39903 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39902 word:=extract 2 2 word.
Lemma width_39902 word:size(payload_39902 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39900 word:=(payload_39902 word)++(payload_39903 word).
Lemma width_39900 word:size(payload_39900 word)= 2.
Proof. unfold payload_39900. rewrite size_cat width_39903 width_39902. reflexivity. Qed.
Definition payload_39893 word:=(payload_39900 word)++(payload_39901 word).
Lemma width_39893 word:size(payload_39893 word)= 4.
Proof. unfold payload_39893. rewrite size_cat width_39901 width_39900. reflexivity. Qed.
Definition payload_39899 word:=extract 11 11 word.
Lemma width_39899 word:size(payload_39899 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39898 word:=extract 10 10 word.
Lemma width_39898 word:size(payload_39898 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39895 word:=(payload_39898 word)++(payload_39899 word).
Lemma width_39895 word:size(payload_39895 word)= 2.
Proof. unfold payload_39895. rewrite size_cat width_39899 width_39898. reflexivity. Qed.
Definition payload_39897 word:=extract 4 4 word.
Lemma width_39897 word:size(payload_39897 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39896 word:=extract 3 3 word.
Lemma width_39896 word:size(payload_39896 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39894 word:=(payload_39896 word)++(payload_39897 word).
Lemma width_39894 word:size(payload_39894 word)= 2.
Proof. unfold payload_39894. rewrite size_cat width_39897 width_39896. reflexivity. Qed.
Definition payload_39892 word:=(payload_39894 word)++(payload_39895 word).
Lemma width_39892 word:size(payload_39892 word)= 4.
Proof. unfold payload_39892. rewrite size_cat width_39895 width_39894. reflexivity. Qed.
Definition payload_39891 word:=(payload_39892 word)++(payload_39893 word).
Lemma width_39891 word:size(payload_39891 word)= 8.
Proof. unfold payload_39891. rewrite size_cat width_39893 width_39892. reflexivity. Qed.
Definition payload_39887 word:=([::false])++(payload_39891 word).
Lemma width_39887 word:size(payload_39887 word)= 9.
Proof. unfold payload_39887. rewrite size_cat width_39891 /=. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let word:=Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Lemma node_39905:TE.vtyp 39905%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39905%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39905 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,1) 39905%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39905%num 14936%num 12 12 (193,1) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39904:TE.vtyp 39904%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39904%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39904 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,2) 39904%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39904%num 14936%num 6 6 (193,2) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39901:TE.vtyp 39901%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39901%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39901 word.
Proof.
 have[TL VL]:=node_39905.
 have[TR VR]:=node_39904.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39901%num(@Eref VarOrder.T 39905%num)(@Eref VarOrder.T 39904%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39905 word) (width_39904 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,3) 39901%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39903:TE.vtyp 39903%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39903%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39903 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,4) 39903%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39903%num 14936%num 5 5 (193,4) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39902:TE.vtyp 39902%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39902 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,5) 39902%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39902%num 14936%num 2 2 (193,5) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39900:TE.vtyp 39900%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39900%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39900 word.
Proof.
 have[TL VL]:=node_39903.
 have[TR VR]:=node_39902.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39900%num(@Eref VarOrder.T 39903%num)(@Eref VarOrder.T 39902%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39903 word) (width_39902 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,6) 39900%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39893:TE.vtyp 39893%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\Store.acc 39893%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39893 word.
Proof.
 have[TL VL]:=node_39901.
 have[TR VR]:=node_39900.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39893%num(@Eref VarOrder.T 39901%num)(@Eref VarOrder.T 39900%num)2 2 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39901 word) (width_39900 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,7) 39893%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39899:TE.vtyp 39899%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39899%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39899 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,8) 39899%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39899%num 14936%num 11 11 (193,8) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39898:TE.vtyp 39898%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39898%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39898 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,9) 39898%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39898%num 14936%num 10 10 (193,9) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39895:TE.vtyp 39895%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39895%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39895 word.
Proof.
 have[TL VL]:=node_39899.
 have[TR VR]:=node_39898.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39895%num(@Eref VarOrder.T 39899%num)(@Eref VarOrder.T 39898%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39899 word) (width_39898 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,10) 39895%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39897:TE.vtyp 39897%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39897%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39897 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,11) 39897%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39897%num 14936%num 4 4 (193,11) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39896:TE.vtyp 39896%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39896 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,12) 39896%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39896%num 14936%num 3 3 (193,12) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39894:TE.vtyp 39894%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39894%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39894 word.
Proof.
 have[TL VL]:=node_39897.
 have[TR VR]:=node_39896.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39894%num(@Eref VarOrder.T 39897%num)(@Eref VarOrder.T 39896%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39897 word) (width_39896 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,13) 39894%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39892:TE.vtyp 39892%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\Store.acc 39892%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39892 word.
Proof.
 have[TL VL]:=node_39895.
 have[TR VR]:=node_39894.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39892%num(@Eref VarOrder.T 39895%num)(@Eref VarOrder.T 39894%num)2 2 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39895 word) (width_39894 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,14) 39892%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39891:TE.vtyp 39891%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8 /\Store.acc 39891%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39891 word.
Proof.
 have[TL VL]:=node_39893.
 have[TR VR]:=node_39892.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39891%num(@Eref VarOrder.T 39893%num)(@Eref VarOrder.T 39892%num)4 4 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39893 word) (width_39892 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,15) 39891%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39887:TE.vtyp 39887%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 9 /\Store.acc 39887%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39887 word.
Proof.
 have[TL VL]:=node_39891.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39887%num(@Eref VarOrder.T 39891%num)(@Econst VarOrder.T(Fuint 1)[::false])8 1 _ _ (erefl true)(erefl true)TL (erefl _) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;reflexivity) (width_39891 word) (erefl _) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,16) 39887%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Theorem leaf_value:
 Store.acc 39396%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 55(payload_39887 word).
Proof.
 have[PayloadType Payload]:=node_39887.
 have W:size(Store.acc 39887%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 9 by rewrite Payload width_39887.
 have[PadType Padding]:=NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::]_ _ 39888%num 39889%num 55(nseq 55 true)(nseq 55 false)(size_nseq _ _)(size_nseq _ _)(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,19)39888%num _ Logic.eq_refl Logic.eq_refl).
 have PadWidth:size(Store.acc 39888%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 55.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39889%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have[_ Cat]:=NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39396%num(@Eref VarOrder.T 39888%num)(@Eref VarOrder.T 39887%num)55 9 _ _ (erefl true)(erefl true)PadType PayloadType(erefl _)(erefl _)PadWidth W(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,20)39396%num _ Logic.eq_refl Logic.eq_refl).
 rewrite Cat !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39889%num 39890%num 0 0(193,18)Logic.eq_refl Logic.eq_refl)(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39890%num 39887%num 8 8(193,17)Logic.eq_refl Logic.eq_refl).
 rewrite(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 9 _ W)Payload. reflexivity.
Qed.
End Actual.
Print Assumptions leaf_value.
End ReferenceCBNEZImmediatePayload.
