From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCAndiImmediate ReferenceBitwiseImmediatePaths.
From NutProof Require ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics ImmediateExtensionSemantics DUTImmediatePayloadFormats.
Module ReferenceCLUIImmediatePayload.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_typed_immediate:
 TE.vtyp 26582%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc 26582%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 46(cat(nseq 12 false)(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))).

Proof.
 have [T26593 E26593]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26593%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,33)26593%num _ (erefl _)(erefl true)).
 have W26593:size(Store.acc 26593%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26593 size_extract.
 have [T26592 E26592]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26592%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,34)26592%num _ (erefl _)(erefl true)).
 have W26592:size(Store.acc 26592%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26592 size_extract.
 have [T26590 E26590]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26590%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,35)26590%num _ (erefl _)(erefl true)).
 have W26590:size(Store.acc 26590%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26590 size_extract.
 have [T26597 E26597]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26597%num 14936%num 4 4 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,36)26597%num _ (erefl _)(erefl true)).
 have W26597:size(Store.acc 26597%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26597 size_extract.
 have [T26596 E26596]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26596%num 14936%num 3 3 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,37)26596%num _ (erefl _)(erefl true)).
 have W26596:size(Store.acc 26596%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26596 size_extract.
 have [T26594 E26594]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26594%num 14936%num 2 2 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,38)26594%num _ (erefl _)(erefl true)).
 have W26594:size(Store.acc 26594%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26594 size_extract.
 have [T26591 E26591]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26591%num (@Eref VarOrder.T 26593%num)(@Eref VarOrder.T 26592%num)1 1 _ _ (erefl true)(erefl true)T26593 T26592 (erefl _)(erefl _)W26593 W26592(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,41)26591%num _ (erefl _)(erefl true)).
 have W26591:size(Store.acc 26591%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E26591 size_cat W26592 W26593.
 have [T26589 E26589]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26589%num (@Eref VarOrder.T 26591%num)(@Eref VarOrder.T 26590%num)2 1 _ _ (erefl true)(erefl true)T26591 T26590 (erefl _)(erefl _)W26591 W26590(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,42)26589%num _ (erefl _)(erefl true)).
 have W26589:size(Store.acc 26589%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E26589 size_cat W26590 W26591.
 have [T26595 E26595]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26595%num (@Eref VarOrder.T 26597%num)(@Eref VarOrder.T 26596%num)1 1 _ _ (erefl true)(erefl true)T26597 T26596 (erefl _)(erefl _)W26597 W26596(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,39)26595%num _ (erefl _)(erefl true)).
 have W26595:size(Store.acc 26595%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E26595 size_cat W26596 W26597.
 have [T26588 E26588]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26588%num (@Eref VarOrder.T 26595%num)(@Eref VarOrder.T 26594%num)2 1 _ _ (erefl true)(erefl true)T26595 T26594 (erefl _)(erefl _)W26595 W26594(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,40)26588%num _ (erefl _)(erefl true)).
 have W26588:size(Store.acc 26588%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E26588 size_cat W26594 W26595.
 have [T26587 E26587]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26587%num (@Eref VarOrder.T 26589%num)(@Eref VarOrder.T 26588%num)3 3 _ _ (erefl true)(erefl true)T26589 T26588 (erefl _)(erefl _)W26589 W26588(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,43)26587%num _ (erefl _)(erefl true)).
 have W26587:size(Store.acc 26587%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 6 by rewrite E26587 size_cat W26588 W26589.
 have Literal:LoCircuit.LoCircuit.value(@Econst VarOrder.T(Fuint 12)(nseq 12 false))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=nseq 12 false.
 { by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_nseq subnn zext0. }
 have[T26583 E26583]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26583%num (@Eref VarOrder.T 26587%num)(@Econst VarOrder.T(Fuint 12)(nseq 12 false))6 12 _ (nseq 12 false) Logic.eq_refl Logic.eq_refl T26587 Logic.eq_refl Logic.eq_refl Literal W26587(size_nseq _ _)(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(309,44)26583%num _ Logic.eq_refl Logic.eq_refl).
 have W26583:size(Store.acc 26583%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 18 by rewrite E26583 size_cat W26587 size_nseq.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,47) 26584%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 26584%num 26585%num 46(nseq 46 true)(nseq 46 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 26584%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 46.
 { rewrite Padding. destruct(~~is_zero(Store.acc 26585%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=T26583.
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,48) 26582%num _ (erefl _) (erefl true).
 have [TCat Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26582%num (@Eref VarOrder.T 26584%num)(@Eref VarOrder.T 26583%num) 46 18 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth W26583 EqCat.
 split;first exact TCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26585%num 26586%num 0 0 (309,46) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26586%num 26583%num 17 17 (309,45) (erefl _) (erefl true)).
 rewrite(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 18 _ W26583).
 rewrite E26583 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26587 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26588 E26589 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26595 E26591 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26593 E26592 E26590 E26597 E26596 E26594.
 f_equal.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 13 (destruct word as [|? word];first reflexivity). reflexivity.

Qed.
End Actual.
End ReferenceCLUIImmediatePayload.
