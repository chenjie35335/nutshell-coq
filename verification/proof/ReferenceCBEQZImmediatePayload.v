From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves ImmediatePayloadNodeSemantics ImmediateExtensionSemantics.
Module ReferenceCBEQZImmediatePayload.






Definition payload_39885 word:=extract 12 12 word.
Lemma width_39885 word:size(payload_39885 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39884 word:=extract 6 6 word.
Lemma width_39884 word:size(payload_39884 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39881 word:=(payload_39884 word)++(payload_39885 word).
Lemma width_39881 word:size(payload_39881 word)= 2.
Proof. unfold payload_39881. rewrite size_cat width_39885 width_39884. reflexivity. Qed.
Definition payload_39883 word:=extract 5 5 word.
Lemma width_39883 word:size(payload_39883 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39882 word:=extract 2 2 word.
Lemma width_39882 word:size(payload_39882 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39880 word:=(payload_39882 word)++(payload_39883 word).
Lemma width_39880 word:size(payload_39880 word)= 2.
Proof. unfold payload_39880. rewrite size_cat width_39883 width_39882. reflexivity. Qed.
Definition payload_39873 word:=(payload_39880 word)++(payload_39881 word).
Lemma width_39873 word:size(payload_39873 word)= 4.
Proof. unfold payload_39873. rewrite size_cat width_39881 width_39880. reflexivity. Qed.
Definition payload_39879 word:=extract 11 11 word.
Lemma width_39879 word:size(payload_39879 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39878 word:=extract 10 10 word.
Lemma width_39878 word:size(payload_39878 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39875 word:=(payload_39878 word)++(payload_39879 word).
Lemma width_39875 word:size(payload_39875 word)= 2.
Proof. unfold payload_39875. rewrite size_cat width_39879 width_39878. reflexivity. Qed.
Definition payload_39877 word:=extract 4 4 word.
Lemma width_39877 word:size(payload_39877 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39876 word:=extract 3 3 word.
Lemma width_39876 word:size(payload_39876 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39874 word:=(payload_39876 word)++(payload_39877 word).
Lemma width_39874 word:size(payload_39874 word)= 2.
Proof. unfold payload_39874. rewrite size_cat width_39877 width_39876. reflexivity. Qed.
Definition payload_39872 word:=(payload_39874 word)++(payload_39875 word).
Lemma width_39872 word:size(payload_39872 word)= 4.
Proof. unfold payload_39872. rewrite size_cat width_39875 width_39874. reflexivity. Qed.
Definition payload_39871 word:=(payload_39872 word)++(payload_39873 word).
Lemma width_39871 word:size(payload_39871 word)= 8.
Proof. unfold payload_39871. rewrite size_cat width_39873 width_39872. reflexivity. Qed.
Definition payload_39867 word:=([::false])++(payload_39871 word).
Lemma width_39867 word:size(payload_39867 word)= 9.
Proof. unfold payload_39867. rewrite size_cat width_39871 /=. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let word:=Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Lemma node_39885:TE.vtyp 39885%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39885%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39885 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,23) 39885%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39885%num 14936%num 12 12 (193,23) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39884:TE.vtyp 39884%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39884%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39884 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,24) 39884%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39884%num 14936%num 6 6 (193,24) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39881:TE.vtyp 39881%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39881%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39881 word.
Proof.
 have[TL VL]:=node_39885.
 have[TR VR]:=node_39884.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39881%num(@Eref VarOrder.T 39885%num)(@Eref VarOrder.T 39884%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39885 word) (width_39884 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,25) 39881%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39883:TE.vtyp 39883%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39883%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39883 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,26) 39883%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39883%num 14936%num 5 5 (193,26) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39882:TE.vtyp 39882%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39882%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39882 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,27) 39882%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39882%num 14936%num 2 2 (193,27) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39880:TE.vtyp 39880%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39880%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39880 word.
Proof.
 have[TL VL]:=node_39883.
 have[TR VR]:=node_39882.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39880%num(@Eref VarOrder.T 39883%num)(@Eref VarOrder.T 39882%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39883 word) (width_39882 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,28) 39880%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39873:TE.vtyp 39873%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\Store.acc 39873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39873 word.
Proof.
 have[TL VL]:=node_39881.
 have[TR VR]:=node_39880.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39873%num(@Eref VarOrder.T 39881%num)(@Eref VarOrder.T 39880%num)2 2 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39881 word) (width_39880 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,29) 39873%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39879:TE.vtyp 39879%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39879 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,30) 39879%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39879%num 14936%num 11 11 (193,30) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39878:TE.vtyp 39878%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39878%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39878 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,31) 39878%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39878%num 14936%num 10 10 (193,31) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39875:TE.vtyp 39875%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39875%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39875 word.
Proof.
 have[TL VL]:=node_39879.
 have[TR VR]:=node_39878.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39875%num(@Eref VarOrder.T 39879%num)(@Eref VarOrder.T 39878%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39879 word) (width_39878 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,32) 39875%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39877:TE.vtyp 39877%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39877%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39877 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,33) 39877%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39877%num 14936%num 4 4 (193,33) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39876:TE.vtyp 39876%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39876%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39876 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,34) 39876%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39876%num 14936%num 3 3 (193,34) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39874:TE.vtyp 39874%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39874%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39874 word.
Proof.
 have[TL VL]:=node_39877.
 have[TR VR]:=node_39876.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39874%num(@Eref VarOrder.T 39877%num)(@Eref VarOrder.T 39876%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39877 word) (width_39876 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,35) 39874%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39872:TE.vtyp 39872%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\Store.acc 39872%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39872 word.
Proof.
 have[TL VL]:=node_39875.
 have[TR VR]:=node_39874.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39872%num(@Eref VarOrder.T 39875%num)(@Eref VarOrder.T 39874%num)2 2 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39875 word) (width_39874 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,36) 39872%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39871:TE.vtyp 39871%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8 /\Store.acc 39871%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39871 word.
Proof.
 have[TL VL]:=node_39873.
 have[TR VR]:=node_39872.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39871%num(@Eref VarOrder.T 39873%num)(@Eref VarOrder.T 39872%num)4 4 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39873 word) (width_39872 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,37) 39871%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39867:TE.vtyp 39867%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 9 /\Store.acc 39867%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39867 word.
Proof.
 have[TL VL]:=node_39871.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39867%num(@Eref VarOrder.T 39871%num)(@Econst VarOrder.T(Fuint 1)[::false])8 1 _ _ (erefl true)(erefl true)TL (erefl _) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;reflexivity) (width_39871 word) (erefl _) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,38) 39867%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Theorem leaf_value:
 Store.acc 39398%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 55(payload_39867 word).
Proof.
 have[PayloadType Payload]:=node_39867.
 have W:size(Store.acc 39867%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 9 by rewrite Payload width_39867.
 have[PadType Padding]:=NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::]_ _ 39868%num 39869%num 55(nseq 55 true)(nseq 55 false)(size_nseq _ _)(size_nseq _ _)(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,41)39868%num _ Logic.eq_refl Logic.eq_refl).
 have PadWidth:size(Store.acc 39868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 55.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39869%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have[_ Cat]:=NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39398%num(@Eref VarOrder.T 39868%num)(@Eref VarOrder.T 39867%num)55 9 _ _ (erefl true)(erefl true)PadType PayloadType(erefl _)(erefl _)PadWidth W(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,42)39398%num _ Logic.eq_refl Logic.eq_refl).
 rewrite Cat !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39869%num 39870%num 0 0(193,40)Logic.eq_refl Logic.eq_refl)(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39870%num 39867%num 8 8(193,39)Logic.eq_refl Logic.eq_refl).
 rewrite(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 9 _ W)Payload. reflexivity.
Qed.
End Actual.
Print Assumptions leaf_value.
End ReferenceCBEQZImmediatePayload.
