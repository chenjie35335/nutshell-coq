From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryInstructionView ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics ImmediateExtensionSemantics DUTImmediatePayloadFormats.
Module ReferenceCADDI16SPImmediate.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_typed_immediate:
 TE.vtyp 26361%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc 26361%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi16sp(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[T26372 E26372]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26372%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(310,119)26372%num _ Logic.eq_refl Logic.eq_refl).
 have W26372:size(Store.acc 26372%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26372 size_extract.
 have[T26371 E26371]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26371%num 14936%num 4 4 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(310,120)26371%num _ Logic.eq_refl Logic.eq_refl).
 have W26371:size(Store.acc 26371%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26371 size_extract.
 have[T26370 E26370]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26370%num (@Eref VarOrder.T (26372%num)) (@Eref VarOrder.T (26371%num)) 1 1 _ _ (erefl true)(erefl true)T26372 T26371 (erefl _)(erefl _)W26372 W26371 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(310,127)26370%num _ Logic.eq_refl Logic.eq_refl).
 have W26370:size(Store.acc 26370%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2.
 { rewrite E26370 size_cat ?W26371 ?W26372. reflexivity. }
 have[T26369 E26369]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26369%num 14936%num 3 3 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(310,121)26369%num _ Logic.eq_refl Logic.eq_refl).
 have W26369:size(Store.acc 26369%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26369 size_extract.
 have[T26368 E26368]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26368%num (@Eref VarOrder.T (26370%num)) (@Eref VarOrder.T (26369%num)) 2 1 _ _ (erefl true)(erefl true)T26370 T26369 (erefl _)(erefl _)W26370 W26369 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,0)26368%num _ Logic.eq_refl Logic.eq_refl).
 have W26368:size(Store.acc 26368%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3.
 { rewrite E26368 size_cat ?W26369 ?W26370. reflexivity. }
 have[T26376 E26376]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26376%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(310,122)26376%num _ Logic.eq_refl Logic.eq_refl).
 have W26376:size(Store.acc 26376%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26376 size_extract.
 have[T26375 E26375]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26375%num 14936%num 2 2 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(310,123)26375%num _ Logic.eq_refl Logic.eq_refl).
 have W26375:size(Store.acc 26375%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26375 size_extract.
 have[T26374 E26374]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26374%num (@Eref VarOrder.T (26376%num)) (@Eref VarOrder.T (26375%num)) 1 1 _ _ (erefl true)(erefl true)T26376 T26375 (erefl _)(erefl _)W26376 W26375 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(310,125)26374%num _ Logic.eq_refl Logic.eq_refl).
 have W26374:size(Store.acc 26374%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2.
 { rewrite E26374 size_cat ?W26375 ?W26376. reflexivity. }
 have[T26373 E26373]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26373%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(310,124)26373%num _ Logic.eq_refl Logic.eq_refl).
 have W26373:size(Store.acc 26373%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26373 size_extract.
 have[T26367 E26367]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26367%num (@Eref VarOrder.T (26374%num)) (@Eref VarOrder.T (26373%num)) 2 1 _ _ (erefl true)(erefl true)T26374 T26373 (erefl _)(erefl _)W26374 W26373 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(310,126)26367%num _ Logic.eq_refl Logic.eq_refl).
 have W26367:size(Store.acc 26367%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3.
 { rewrite E26367 size_cat ?W26373 ?W26374. reflexivity. }
 have[T26366 E26366]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26366%num (@Eref VarOrder.T (26368%num)) (@Eref VarOrder.T (26367%num)) 3 3 _ _ (erefl true)(erefl true)T26368 T26367 (erefl _)(erefl _)W26368 W26367 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,1)26366%num _ Logic.eq_refl Logic.eq_refl).
 have W26366:size(Store.acc 26366%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 6.
 { rewrite E26366 size_cat ?W26367 ?W26368. reflexivity. }
 have[T26362 E26362]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26362%num (@Eref VarOrder.T (26366%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; false]) 6 4 _ _ (erefl true)(erefl true)T26366 (erefl _) (erefl _)(erefl _)W26366 (erefl _) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,2)26362%num _ Logic.eq_refl Logic.eq_refl).
 have W26362:size(Store.acc 26362%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 10.
 { rewrite E26362 size_cat  ?W26366. reflexivity. }
 have[T26365 E26365]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26365%num 26362%num 9 9 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,3)26365%num _ Logic.eq_refl Logic.eq_refl).
 have W26365:size(Store.acc 26365%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26365 size_extract.
 have[T26364 E26364]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 26364%num 26365%num 0 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,4)26364%num _ Logic.eq_refl Logic.eq_refl).
 have W26364:size(Store.acc 26364%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E26364 size_extract.
 have[T26363 E26363]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::]_ _ 26363%num 26364%num 54 (nseq 54 true)(nseq 54 false)(size_nseq _ _)(size_nseq _ _) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,5)26363%num _ Logic.eq_refl Logic.eq_refl).
 have W26363:size(Store.acc 26363%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 54.
 { rewrite E26363. case:(~~is_zero(Store.acc 26364%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact(size_nseq _ _). }
 have[T26361 E26361]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 26361%num (@Eref VarOrder.T (26363%num)) (@Eref VarOrder.T (26362%num)) 54 10 _ _ (erefl true)(erefl true)T26363 T26362 (erefl _)(erefl _)W26363 W26362 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,6)26361%num _ Logic.eq_refl Logic.eq_refl).
 have W26361:size(Store.acc 26361%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
 { rewrite E26361 size_cat ?W26362 ?W26363. reflexivity. }
 split;first exact T26361.
 have Extended:Store.acc 26361%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 54(Store.acc 26362%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite E26361 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26363 E26364 E26365.
   exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 10 _ W26362). }
 rewrite Extended.
 rewrite E26362 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26366 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26367 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26373 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26374 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26375 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26376 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26368 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26369 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26370 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26371 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E26372 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 have WordWidth:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_size view.
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi16sp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi16sp_payload.
 move:WordWidth. generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word Width.
 do 32(destruct word as[|? word];first discriminate Width). destruct word;last discriminate Width. vm_compute;reflexivity.
Qed.
Theorem actual_immediate:
 Store.acc 26361%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi16sp(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(proj2 actual_typed_immediate). Qed.
End Actual.
End ReferenceCADDI16SPImmediate.
