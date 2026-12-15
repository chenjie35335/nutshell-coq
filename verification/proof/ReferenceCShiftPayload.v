From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceImmediateMuxSemantics.
From NutProof Require ImmediatePayloadNodeSemantics.
Module ReferenceCShiftPayload.
Lemma cslli_payload {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 39392%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have [T39978 E39978]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39930%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,101)39930%num _ (erefl _)(erefl true)).
 have W39978:size(Store.acc 39930%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39978 size_extract.
 have [T39977 E39977]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39929%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,102)39929%num _ (erefl _)(erefl true)).
 have W39977:size(Store.acc 39929%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39977 size_extract.
 have [T39975 E39975]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39927%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,104)39927%num _ (erefl _)(erefl true)).
 have W39975:size(Store.acc 39927%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39975 size_extract.
 have [T39974 E39974]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39926%num 14936%num 4 4 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,106)39926%num _ (erefl _)(erefl true)).
 have W39974:size(Store.acc 39926%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39974 size_extract.
 have [T39973 E39973]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39925%num 14936%num 3 3 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,107)39925%num _ (erefl _)(erefl true)).
 have W39973:size(Store.acc 39925%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39973 size_extract.
 have [T39971 E39971]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39923%num 14936%num 2 2 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,109)39923%num _ (erefl _)(erefl true)).
 have W39971:size(Store.acc 39923%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39971 size_extract.
 have [T39976 E39976]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39928%num (@Eref VarOrder.T 39930%num)(@Eref VarOrder.T 39929%num)1 1 _ _ (erefl true)(erefl true)T39978 T39977 (erefl _)(erefl _)W39978 W39977(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,103)39928%num _ (erefl _)(erefl true)).
 have W39976:size(Store.acc 39928%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E39976 size_cat W39977 W39978.
 have [T39970 E39970]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39922%num (@Eref VarOrder.T 39928%num)(@Eref VarOrder.T 39927%num)2 1 _ _ (erefl true)(erefl true)T39976 T39975 (erefl _)(erefl _)W39976 W39975(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,105)39922%num _ (erefl _)(erefl true)).
 have W39970:size(Store.acc 39922%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E39970 size_cat W39975 W39976.
 have [T39972 E39972]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39924%num (@Eref VarOrder.T 39926%num)(@Eref VarOrder.T 39925%num)1 1 _ _ (erefl true)(erefl true)T39974 T39973 (erefl _)(erefl _)W39974 W39973(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,108)39924%num _ (erefl _)(erefl true)).
 have W39972:size(Store.acc 39924%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E39972 size_cat W39973 W39974.
 have [T39969 E39969]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39921%num (@Eref VarOrder.T 39924%num)(@Eref VarOrder.T 39923%num)2 1 _ _ (erefl true)(erefl true)T39972 T39971 (erefl _)(erefl _)W39972 W39971(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,110)39921%num _ (erefl _)(erefl true)).
 have W39969:size(Store.acc 39921%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E39969 size_cat W39971 W39972.
 have [T39965 E39965]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39392%num (@Eref VarOrder.T 39922%num)(@Eref VarOrder.T 39921%num)3 3 _ _ (erefl true)(erefl true)T39970 T39969 (erefl _)(erefl _)W39970 W39969(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,111)39392%num _ (erefl _)(erefl true)).
 have W39965:size(Store.acc 39392%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 6 by rewrite E39965 size_cat W39969 W39970.
 rewrite E39965 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39969 E39970 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39972 E39976 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39978 E39977 E39975 E39974 E39973 E39971.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 13(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma csrli_payload {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 39390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have [T39978 E39978]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39940%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,90)39940%num _ (erefl _)(erefl true)).
 have W39978:size(Store.acc 39940%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39978 size_extract.
 have [T39977 E39977]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39939%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,91)39939%num _ (erefl _)(erefl true)).
 have W39977:size(Store.acc 39939%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39977 size_extract.
 have [T39975 E39975]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39937%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,93)39937%num _ (erefl _)(erefl true)).
 have W39975:size(Store.acc 39937%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39975 size_extract.
 have [T39974 E39974]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39936%num 14936%num 4 4 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,95)39936%num _ (erefl _)(erefl true)).
 have W39974:size(Store.acc 39936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39974 size_extract.
 have [T39973 E39973]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39935%num 14936%num 3 3 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,96)39935%num _ (erefl _)(erefl true)).
 have W39973:size(Store.acc 39935%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39973 size_extract.
 have [T39971 E39971]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39933%num 14936%num 2 2 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,98)39933%num _ (erefl _)(erefl true)).
 have W39971:size(Store.acc 39933%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39971 size_extract.
 have [T39976 E39976]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39938%num (@Eref VarOrder.T 39940%num)(@Eref VarOrder.T 39939%num)1 1 _ _ (erefl true)(erefl true)T39978 T39977 (erefl _)(erefl _)W39978 W39977(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,92)39938%num _ (erefl _)(erefl true)).
 have W39976:size(Store.acc 39938%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E39976 size_cat W39977 W39978.
 have [T39970 E39970]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39932%num (@Eref VarOrder.T 39938%num)(@Eref VarOrder.T 39937%num)2 1 _ _ (erefl true)(erefl true)T39976 T39975 (erefl _)(erefl _)W39976 W39975(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,94)39932%num _ (erefl _)(erefl true)).
 have W39970:size(Store.acc 39932%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E39970 size_cat W39975 W39976.
 have [T39972 E39972]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39934%num (@Eref VarOrder.T 39936%num)(@Eref VarOrder.T 39935%num)1 1 _ _ (erefl true)(erefl true)T39974 T39973 (erefl _)(erefl _)W39974 W39973(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,97)39934%num _ (erefl _)(erefl true)).
 have W39972:size(Store.acc 39934%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E39972 size_cat W39973 W39974.
 have [T39969 E39969]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39931%num (@Eref VarOrder.T 39934%num)(@Eref VarOrder.T 39933%num)2 1 _ _ (erefl true)(erefl true)T39972 T39971 (erefl _)(erefl _)W39972 W39971(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,99)39931%num _ (erefl _)(erefl true)).
 have W39969:size(Store.acc 39931%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E39969 size_cat W39971 W39972.
 have [T39965 E39965]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39390%num (@Eref VarOrder.T 39932%num)(@Eref VarOrder.T 39931%num)3 3 _ _ (erefl true)(erefl true)T39970 T39969 (erefl _)(erefl _)W39970 W39969(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,100)39390%num _ (erefl _)(erefl true)).
 have W39965:size(Store.acc 39390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 6 by rewrite E39965 size_cat W39969 W39970.
 rewrite E39965 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39969 E39970 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39972 E39976 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39978 E39977 E39975 E39974 E39973 E39971.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 13(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma csrai_payload {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 39388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have [T39978 E39978]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39957%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,71)39957%num _ (erefl _)(erefl true)).
 have W39978:size(Store.acc 39957%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39978 size_extract.
 have [T39977 E39977]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39956%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,72)39956%num _ (erefl _)(erefl true)).
 have W39977:size(Store.acc 39956%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39977 size_extract.
 have [T39975 E39975]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39954%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,74)39954%num _ (erefl _)(erefl true)).
 have W39975:size(Store.acc 39954%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39975 size_extract.
 have [T39974 E39974]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39953%num 14936%num 4 4 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,76)39953%num _ (erefl _)(erefl true)).
 have W39974:size(Store.acc 39953%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39974 size_extract.
 have [T39973 E39973]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39952%num 14936%num 3 3 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,77)39952%num _ (erefl _)(erefl true)).
 have W39973:size(Store.acc 39952%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39973 size_extract.
 have [T39971 E39971]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39950%num 14936%num 2 2 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,79)39950%num _ (erefl _)(erefl true)).
 have W39971:size(Store.acc 39950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39971 size_extract.
 have [T39976 E39976]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39955%num (@Eref VarOrder.T 39957%num)(@Eref VarOrder.T 39956%num)1 1 _ _ (erefl true)(erefl true)T39978 T39977 (erefl _)(erefl _)W39978 W39977(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,73)39955%num _ (erefl _)(erefl true)).
 have W39976:size(Store.acc 39955%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E39976 size_cat W39977 W39978.
 have [T39970 E39970]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39949%num (@Eref VarOrder.T 39955%num)(@Eref VarOrder.T 39954%num)2 1 _ _ (erefl true)(erefl true)T39976 T39975 (erefl _)(erefl _)W39976 W39975(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,75)39949%num _ (erefl _)(erefl true)).
 have W39970:size(Store.acc 39949%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E39970 size_cat W39975 W39976.
 have [T39972 E39972]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39951%num (@Eref VarOrder.T 39953%num)(@Eref VarOrder.T 39952%num)1 1 _ _ (erefl true)(erefl true)T39974 T39973 (erefl _)(erefl _)W39974 W39973(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,78)39951%num _ (erefl _)(erefl true)).
 have W39972:size(Store.acc 39951%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E39972 size_cat W39973 W39974.
 have [T39969 E39969]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39948%num (@Eref VarOrder.T 39951%num)(@Eref VarOrder.T 39950%num)2 1 _ _ (erefl true)(erefl true)T39972 T39971 (erefl _)(erefl _)W39972 W39971(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,80)39948%num _ (erefl _)(erefl true)).
 have W39969:size(Store.acc 39948%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E39969 size_cat W39971 W39972.
 have [T39965 E39965]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39388%num (@Eref VarOrder.T 39949%num)(@Eref VarOrder.T 39948%num)3 3 _ _ (erefl true)(erefl true)T39970 T39969 (erefl _)(erefl _)W39970 W39969(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,81)39388%num _ (erefl _)(erefl true)).
 have W39965:size(Store.acc 39388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 6 by rewrite E39965 size_cat W39969 W39970.
 rewrite E39965 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39969 E39970 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39972 E39976 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39978 E39977 E39975 E39974 E39973 E39971.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 13(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
End ReferenceCShiftPayload.
