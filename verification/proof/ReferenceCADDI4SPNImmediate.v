From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryInstructionView ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics DUTImmediatePayloadFormats.
Module ReferenceCADDI4SPNImmediate.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_typed_immediate:
 TE.vtyp 26329%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc 26329%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi4spn(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[T26337 E26337]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26337%num 14936%num 10 10 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,17)26337%num _ Logic.eq_refl Logic.eq_refl).
 have W26337:size(Store.acc 26337%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26337 size_extract.
 have[T26336 E26336]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26336%num 14936%num 9 9 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,18)26336%num _ Logic.eq_refl Logic.eq_refl).
 have W26336:size(Store.acc 26336%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26336 size_extract.
 have[T26339 E26339]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26339%num 14936%num 8 8 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,19)26339%num _ Logic.eq_refl Logic.eq_refl).
 have W26339:size(Store.acc 26339%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26339 size_extract.
 have[T26338 E26338]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26338%num 14936%num 7 7 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,20)26338%num _ Logic.eq_refl Logic.eq_refl).
 have W26338:size(Store.acc 26338%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26338 size_extract.
 have[T26343 E26343]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26343%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,21)26343%num _ Logic.eq_refl Logic.eq_refl).
 have W26343:size(Store.acc 26343%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26343 size_extract.
 have[T26342 E26342]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26342%num 14936%num 11 11 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,22)26342%num _ Logic.eq_refl Logic.eq_refl).
 have W26342:size(Store.acc 26342%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26342 size_extract.
 have[T26345 E26345]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26345%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,23)26345%num _ Logic.eq_refl Logic.eq_refl).
 have W26345:size(Store.acc 26345%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26345 size_extract.
 have[T26344 E26344]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26344%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,24)26344%num _ Logic.eq_refl Logic.eq_refl).
 have W26344:size(Store.acc 26344%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26344 size_extract.
 have[T26340 E26340]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26340%num (@Eref VarOrder.T (26345%num)) (@Eref VarOrder.T (26344%num)) 1 1 _ _ (erefl true)(erefl true)T26345 T26344 (erefl _)(erefl _)W26345 W26344 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,25)26340%num _ Logic.eq_refl Logic.eq_refl).
 have W26340:size(Store.acc 26340%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2.
 { rewrite E26340 size_cat ?W26344 ?W26345. reflexivity. }
 have[T26341 E26341]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26341%num (@Eref VarOrder.T (26343%num)) (@Eref VarOrder.T (26342%num)) 1 1 _ _ (erefl true)(erefl true)T26343 T26342 (erefl _)(erefl _)W26343 W26342 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,26)26341%num _ Logic.eq_refl Logic.eq_refl).
 have W26341:size(Store.acc 26341%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2.
 { rewrite E26341 size_cat ?W26342 ?W26343. reflexivity. }
 have[T26332 E26332]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26332%num (@Eref VarOrder.T (26341%num)) (@Eref VarOrder.T (26340%num)) 2 2 _ _ (erefl true)(erefl true)T26341 T26340 (erefl _)(erefl _)W26341 W26340 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,27)26332%num _ Logic.eq_refl Logic.eq_refl).
 have W26332:size(Store.acc 26332%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 4.
 { rewrite E26332 size_cat ?W26340 ?W26341. reflexivity. }
 have[T26334 E26334]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26334%num (@Eref VarOrder.T (26339%num)) (@Eref VarOrder.T (26338%num)) 1 1 _ _ (erefl true)(erefl true)T26339 T26338 (erefl _)(erefl _)W26339 W26338 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,28)26334%num _ Logic.eq_refl Logic.eq_refl).
 have W26334:size(Store.acc 26334%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2.
 { rewrite E26334 size_cat ?W26338 ?W26339. reflexivity. }
 have[T26335 E26335]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26335%num (@Eref VarOrder.T (26337%num)) (@Eref VarOrder.T (26336%num)) 1 1 _ _ (erefl true)(erefl true)T26337 T26336 (erefl _)(erefl _)W26337 W26336 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,29)26335%num _ Logic.eq_refl Logic.eq_refl).
 have W26335:size(Store.acc 26335%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2.
 { rewrite E26335 size_cat ?W26336 ?W26337. reflexivity. }
 have[T26333 E26333]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26333%num (@Eref VarOrder.T (26335%num)) (@Eref VarOrder.T (26334%num)) 2 2 _ _ (erefl true)(erefl true)T26335 T26334 (erefl _)(erefl _)W26335 W26334 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,30)26333%num _ Logic.eq_refl Logic.eq_refl).
 have W26333:size(Store.acc 26333%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 4.
 { rewrite E26333 size_cat ?W26334 ?W26335. reflexivity. }
 have[T26331 E26331]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26331%num (@Eref VarOrder.T (26333%num)) (@Eref VarOrder.T (26332%num)) 4 4 _ _ (erefl true)(erefl true)T26333 T26332 (erefl _)(erefl _)W26333 W26332 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,31)26331%num _ Logic.eq_refl Logic.eq_refl).
 have W26331:size(Store.acc 26331%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 8.
 { rewrite E26331 size_cat ?W26332 ?W26333. reflexivity. }
 have[T26330 E26330]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26330%num (@Eref VarOrder.T (26331%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 8 2 _ _ (erefl true)(erefl true)T26331 (erefl _) (erefl _)(erefl _)W26331 (erefl _) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,32)26330%num _ Logic.eq_refl Logic.eq_refl).
 have W26330:size(Store.acc 26330%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 10.
 { rewrite E26330 size_cat  ?W26331. reflexivity. }
 have[T26329 E26329]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26329%num (@Econst VarOrder.T (Fuint 54) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (26330%num)) 54 10 _ _ (erefl true)(erefl true)(erefl _) T26330 (erefl _)(erefl _)(erefl _) W26330 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,33)26329%num _ Logic.eq_refl Logic.eq_refl).
 have W26329:size(Store.acc 26329%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
 { rewrite E26329 size_cat ?W26330 . reflexivity. }
 split;first exact T26329.
 rewrite E26329 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26330 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26331 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26333 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26335 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26334 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26332 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26341 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26340 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26344 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26345 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26342 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26343 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26338 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26339 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26336 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26337 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 have WordWidth:size(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 32.
 { rewrite(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view).
   case:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   case:(is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[reflexivity|exact(size_low _ _)]. }
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi4spn,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi4spn_payload.
 move:WordWidth. generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word Width.
 do 32(destruct word as[|? word];first discriminate Width). destruct word;last discriminate Width. vm_compute;reflexivity.
Qed.
Theorem actual_immediate:
 Store.acc 26329%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi4spn(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(proj2 actual_typed_immediate). Qed.
End Actual.
End ReferenceCADDI4SPNImmediate.
