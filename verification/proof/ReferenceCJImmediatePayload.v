From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves ImmediatePayloadNodeSemantics ImmediateExtensionSemantics.
Module ReferenceCJImmediatePayload.






Definition payload_39838 word:=extract 12 12 word.
Lemma width_39838 word:size(payload_39838 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39837 word:=extract 8 8 word.
Lemma width_39837 word:size(payload_39837 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39836 word:=(payload_39837 word)++(payload_39838 word).
Lemma width_39836 word:size(payload_39836 word)= 2.
Proof. unfold payload_39836. rewrite size_cat width_39838 width_39837. reflexivity. Qed.
Definition payload_39835 word:=extract 10 10 word.
Lemma width_39835 word:size(payload_39835 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39830 word:=(payload_39835 word)++(payload_39836 word).
Lemma width_39830 word:size(payload_39830 word)= 3.
Proof. unfold payload_39830. rewrite size_cat width_39836 width_39835. reflexivity. Qed.
Definition payload_39834 word:=extract 9 9 word.
Lemma width_39834 word:size(payload_39834 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39833 word:=extract 6 6 word.
Lemma width_39833 word:size(payload_39833 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39832 word:=(payload_39833 word)++(payload_39834 word).
Lemma width_39832 word:size(payload_39832 word)= 2.
Proof. unfold payload_39832. rewrite size_cat width_39834 width_39833. reflexivity. Qed.
Definition payload_39831 word:=extract 7 7 word.
Lemma width_39831 word:size(payload_39831 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39829 word:=(payload_39831 word)++(payload_39832 word).
Lemma width_39829 word:size(payload_39829 word)= 3.
Proof. unfold payload_39829. rewrite size_cat width_39832 width_39831. reflexivity. Qed.
Definition payload_39820 word:=(payload_39829 word)++(payload_39830 word).
Lemma width_39820 word:size(payload_39820 word)= 6.
Proof. unfold payload_39820. rewrite size_cat width_39830 width_39829. reflexivity. Qed.
Definition payload_39828 word:=extract 2 2 word.
Lemma width_39828 word:size(payload_39828 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39827 word:=extract 11 11 word.
Lemma width_39827 word:size(payload_39827 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39826 word:=(payload_39827 word)++(payload_39828 word).
Lemma width_39826 word:size(payload_39826 word)= 2.
Proof. unfold payload_39826. rewrite size_cat width_39828 width_39827. reflexivity. Qed.
Definition payload_39825 word:=extract 5 5 word.
Lemma width_39825 word:size(payload_39825 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39822 word:=(payload_39825 word)++(payload_39826 word).
Lemma width_39822 word:size(payload_39822 word)= 3.
Proof. unfold payload_39822. rewrite size_cat width_39826 width_39825. reflexivity. Qed.
Definition payload_39824 word:=extract 4 4 word.
Lemma width_39824 word:size(payload_39824 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39823 word:=extract 3 3 word.
Lemma width_39823 word:size(payload_39823 word)= 1.
Proof. exact(size_extract _ _ _). Qed.
Definition payload_39821 word:=(payload_39823 word)++(payload_39824 word).
Lemma width_39821 word:size(payload_39821 word)= 2.
Proof. unfold payload_39821. rewrite size_cat width_39824 width_39823. reflexivity. Qed.
Definition payload_39819 word:=(payload_39821 word)++(payload_39822 word).
Lemma width_39819 word:size(payload_39819 word)= 5.
Proof. unfold payload_39819. rewrite size_cat width_39822 width_39821. reflexivity. Qed.
Definition payload_39818 word:=(payload_39819 word)++(payload_39820 word).
Lemma width_39818 word:size(payload_39818 word)= 11.
Proof. unfold payload_39818. rewrite size_cat width_39820 width_39819. reflexivity. Qed.
Definition payload_39814 word:=([::false])++(payload_39818 word).
Lemma width_39814 word:size(payload_39814 word)= 12.
Proof. unfold payload_39814. rewrite size_cat width_39818 /=. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let word:=Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Lemma node_39838:TE.vtyp 39838%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39838%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39838 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,74) 39838%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39838%num 14936%num 12 12 (193,74) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39837:TE.vtyp 39837%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39837%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39837 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,75) 39837%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39837%num 14936%num 8 8 (193,75) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39836:TE.vtyp 39836%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39836%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39836 word.
Proof.
 have[TL VL]:=node_39838.
 have[TR VR]:=node_39837.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39836%num(@Eref VarOrder.T 39838%num)(@Eref VarOrder.T 39837%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39838 word) (width_39837 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,76) 39836%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39835:TE.vtyp 39835%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39835%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39835 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,77) 39835%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39835%num 14936%num 10 10 (193,77) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39830:TE.vtyp 39830%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\Store.acc 39830%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39830 word.
Proof.
 have[TL VL]:=node_39836.
 have[TR VR]:=node_39835.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39830%num(@Eref VarOrder.T 39836%num)(@Eref VarOrder.T 39835%num)2 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39836 word) (width_39835 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,78) 39830%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39834:TE.vtyp 39834%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39834%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39834 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,79) 39834%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39834%num 14936%num 9 9 (193,79) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39833:TE.vtyp 39833%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39833%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39833 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,80) 39833%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39833%num 14936%num 6 6 (193,80) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39832:TE.vtyp 39832%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39832%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39832 word.
Proof.
 have[TL VL]:=node_39834.
 have[TR VR]:=node_39833.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39832%num(@Eref VarOrder.T 39834%num)(@Eref VarOrder.T 39833%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39834 word) (width_39833 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,81) 39832%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39831:TE.vtyp 39831%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39831%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39831 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,82) 39831%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39831%num 14936%num 7 7 (193,82) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39829:TE.vtyp 39829%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\Store.acc 39829%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39829 word.
Proof.
 have[TL VL]:=node_39832.
 have[TR VR]:=node_39831.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39829%num(@Eref VarOrder.T 39832%num)(@Eref VarOrder.T 39831%num)2 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39832 word) (width_39831 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,83) 39829%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39820:TE.vtyp 39820%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 /\Store.acc 39820%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39820 word.
Proof.
 have[TL VL]:=node_39830.
 have[TR VR]:=node_39829.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39820%num(@Eref VarOrder.T 39830%num)(@Eref VarOrder.T 39829%num)3 3 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39830 word) (width_39829 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,84) 39820%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39828:TE.vtyp 39828%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39828%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39828 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,85) 39828%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39828%num 14936%num 2 2 (193,85) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39827:TE.vtyp 39827%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39827%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39827 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,86) 39827%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39827%num 14936%num 11 11 (193,86) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39826:TE.vtyp 39826%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39826%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39826 word.
Proof.
 have[TL VL]:=node_39828.
 have[TR VR]:=node_39827.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39826%num(@Eref VarOrder.T 39828%num)(@Eref VarOrder.T 39827%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39828 word) (width_39827 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,87) 39826%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39825:TE.vtyp 39825%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39825%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39825 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,88) 39825%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39825%num 14936%num 5 5 (193,88) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39822:TE.vtyp 39822%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\Store.acc 39822%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39822 word.
Proof.
 have[TL VL]:=node_39826.
 have[TR VR]:=node_39825.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39822%num(@Eref VarOrder.T 39826%num)(@Eref VarOrder.T 39825%num)2 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39826 word) (width_39825 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,89) 39822%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39824:TE.vtyp 39824%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39824%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39824 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,90) 39824%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39824%num 14936%num 4 4 (193,90) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39823:TE.vtyp 39823%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 39823%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39823 word.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,91) 39823%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 split;first exact T.
 exact(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39823%num 14936%num 3 3 (193,91) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma node_39821:TE.vtyp 39821%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 39821%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39821 word.
Proof.
 have[TL VL]:=node_39824.
 have[TR VR]:=node_39823.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39821%num(@Eref VarOrder.T 39824%num)(@Eref VarOrder.T 39823%num)1 1 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39824 word) (width_39823 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,92) 39821%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39819:TE.vtyp 39819%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\Store.acc 39819%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39819 word.
Proof.
 have[TL VL]:=node_39822.
 have[TR VR]:=node_39821.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39819%num(@Eref VarOrder.T 39822%num)(@Eref VarOrder.T 39821%num)3 2 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39822 word) (width_39821 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,93) 39819%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39818:TE.vtyp 39818%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 11 /\Store.acc 39818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39818 word.
Proof.
 have[TL VL]:=node_39820.
 have[TR VR]:=node_39819.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39818%num(@Eref VarOrder.T 39820%num)(@Eref VarOrder.T 39819%num)6 5 _ _ (erefl true)(erefl true)TL TR ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VR) (width_39820 word) (width_39819 word) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,94) 39818%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Lemma node_39814:TE.vtyp 39814%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12 /\Store.acc 39814%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=payload_39814 word.
Proof.
 have[TL VL]:=node_39818.
 exact(NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39814%num(@Eref VarOrder.T 39818%num)(@Econst VarOrder.T(Fuint 1)[::false])11 1 _ _ (erefl true)(erefl true)TL (erefl _) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact VL) ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;reflexivity) (width_39818 word) (erefl _) (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (193,95) 39814%num _ Logic.eq_refl Logic.eq_refl)).
Qed.
Theorem leaf_value:
 Store.acc 39402%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(payload_39814 word).
Proof.
 have[PayloadType Payload]:=node_39814.
 have W:size(Store.acc 39814%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 12 by rewrite Payload width_39814.
 have[PadType Padding]:=NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::]_ _ 39815%num 39816%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _)(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,98)39815%num _ Logic.eq_refl Logic.eq_refl).
 have PadWidth:size(Store.acc 39815%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39816%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have[_ Cat]:=NutProof.ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39402%num(@Eref VarOrder.T 39815%num)(@Eref VarOrder.T 39814%num)52 12 _ _ (erefl true)(erefl true)PadType PayloadType(erefl _)(erefl _)PadWidth W(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(193,99)39402%num _ Logic.eq_refl Logic.eq_refl).
 rewrite Cat !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39816%num 39817%num 0 0(193,97)Logic.eq_refl Logic.eq_refl)(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39817%num 39814%num 11 11(193,96)Logic.eq_refl Logic.eq_refl).
 rewrite(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ W)Payload. reflexivity.
Qed.
End Actual.
Print Assumptions leaf_value.
End ReferenceCJImmediatePayload.
