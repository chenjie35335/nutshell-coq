From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCAndiImmediate ReferenceBitwiseImmediatePaths.
From NutProof Require ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics ImmediateExtensionSemantics DUTImmediatePayloadFormats.
Module ReferenceCADDIImmediatePayload.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_typed_immediate : TE.vtyp 26457%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\Store.acc 26457%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 58(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have [T26499 E26499]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26499%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,123)26499%num _ (erefl _)(erefl true)).
 have W26499:size(Store.acc 26499%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26499 size_extract.
 have [T26498 E26498]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26498%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,124)26498%num _ (erefl _)(erefl true)).
 have W26498:size(Store.acc 26498%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26498 size_extract.
 have [T26496 E26496]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26496%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,125)26496%num _ (erefl _)(erefl true)).
 have W26496:size(Store.acc 26496%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26496 size_extract.
 have [T26503 E26503]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26503%num 14936%num 4 4 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,126)26503%num _ (erefl _)(erefl true)).
 have W26503:size(Store.acc 26503%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26503 size_extract.
 have [T26502 E26502]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26502%num 14936%num 3 3 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (309,127)26502%num _ (erefl _)(erefl true)).
 have W26502:size(Store.acc 26502%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26502 size_extract.
 have [T26500 E26500]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 26500%num 14936%num 2 2 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (310,0)26500%num _ (erefl _)(erefl true)).
 have W26500:size(Store.acc 26500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26500 size_extract.
 have [T26497 E26497]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26497%num (@Eref VarOrder.T 26499%num)(@Eref VarOrder.T 26498%num)1 1 _ _ (erefl true)(erefl true)T26499 T26498 (erefl _)(erefl _)W26499 W26498(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (310,3)26497%num _ (erefl _)(erefl true)).
 have W26497:size(Store.acc 26497%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E26497 size_cat W26498 W26499.
 have [T26495 E26495]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26495%num (@Eref VarOrder.T 26497%num)(@Eref VarOrder.T 26496%num)2 1 _ _ (erefl true)(erefl true)T26497 T26496 (erefl _)(erefl _)W26497 W26496(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (310,4)26495%num _ (erefl _)(erefl true)).
 have W26495:size(Store.acc 26495%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E26495 size_cat W26496 W26497.
 have [T26501 E26501]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26501%num (@Eref VarOrder.T 26503%num)(@Eref VarOrder.T 26502%num)1 1 _ _ (erefl true)(erefl true)T26503 T26502 (erefl _)(erefl _)W26503 W26502(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (310,1)26501%num _ (erefl _)(erefl true)).
 have W26501:size(Store.acc 26501%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E26501 size_cat W26502 W26503.
 have [T26494 E26494]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26494%num (@Eref VarOrder.T 26501%num)(@Eref VarOrder.T 26500%num)2 1 _ _ (erefl true)(erefl true)T26501 T26500 (erefl _)(erefl _)W26501 W26500(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (310,2)26494%num _ (erefl _)(erefl true)).
 have W26494:size(Store.acc 26494%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E26494 size_cat W26500 W26501.
 have [T26490 E26490]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26490%num (@Eref VarOrder.T 26495%num)(@Eref VarOrder.T 26494%num)3 3 _ _ (erefl true)(erefl true)T26495 T26494 (erefl _)(erefl _)W26495 W26494(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (310,5)26490%num _ (erefl _)(erefl true)).
 have W26490:size(Store.acc 26490%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 6 by rewrite E26490 size_cat W26494 W26495.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (310,8) 26491%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 26491%num 26492%num 58(nseq 58 true)(nseq 58 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 26491%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 58.
 { rewrite Padding. destruct(~~is_zero(Store.acc 26492%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=T26490.
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (310,9) 26457%num _ (erefl _) (erefl true).
 have [TCat Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 26457%num (@Eref VarOrder.T 26491%num)(@Eref VarOrder.T 26490%num) 58 6 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth W26490 EqCat.
 split;first exact TCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26492%num 26493%num 0 0 (310,7) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26493%num 26490%num 5 5 (310,6) (erefl _) (erefl true)).
 rewrite(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 6 _ W26490).
 rewrite E26490 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26494 E26495 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26501 E26497 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26499 E26498 E26496 E26503 E26502 E26500.
 f_equal.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 13 (destruct word as [|? word];first reflexivity). reflexivity.

Qed.
End Actual.
End ReferenceCADDIImmediatePayload.
