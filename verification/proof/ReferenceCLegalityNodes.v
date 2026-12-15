From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves RVCFamilyGuards.
Module ReferenceCLegalityNodes.
Local Opaque extract low.
Lemma neq_zero5 word:size word= 5 ->LoFirrtl.binop_bcmp Bneq word[::false]=[::word!=zeros 5].
Proof. move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0. reflexivity. Qed.
Lemma neq_zero6 word:size word= 6 ->LoFirrtl.binop_bcmp Bneq word[::false]=[::word!=zeros 6].
Proof. move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0. reflexivity. Qed.
Lemma neq_zero8 word:size word= 8 ->LoFirrtl.binop_bcmp Bneq word[::false]=[::word!=zeros 8].
Proof. move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0. reflexivity. Qed.
Lemma neq_two5 word:size word= 5 ->LoFirrtl.binop_bcmp Bneq word[::false;true]=[::word!=from_nat 5 2].
Proof. move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let word:=Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Lemma type_36065:TE.vtyp 36065%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (226,12) 36065%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_36065:Store.acc 36065%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 12 5 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36065%num 14936%num 12 5 (226,12) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_36063:TE.vtyp 36063%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (226,13) 36063%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_36065 in T. exact T.
Qed.
Lemma value_36063:Store.acc 36063%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 12 5 word)!= zeros 8].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (226,13) 36063%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_36065 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_36065 in Value.
 change(Store.acc 36063%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 12 5 word)[::false]))in Value.
 have Width:size(extract 12 5 word)= 8 by rewrite size_extract.
 rewrite(neq_zero8 _ Width)in Value.
 by case:((extract 12 5 word)!= zeros 8)in Value|-*.
Qed.
Lemma type_40451:TE.vtyp 40451%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,28) 40451%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40451:Store.acc 40451%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40451%num 14936%num 11 7 (187,28) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40447:TE.vtyp 40447%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,29) 40447%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40451 in T. exact T.
Qed.
Lemma value_40447:Store.acc 40447%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,29) 40447%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40451 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40451 in Value.
 change(Store.acc 40447%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40450:TE.vtyp 40450%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,30) 40450%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40450:Store.acc 40450%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 12 12 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40450%num 14936%num 12 12 (187,30) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40449:TE.vtyp 40449%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,31) 40449%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40449:Store.acc 40449%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40449%num 14936%num 6 2 (187,31) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40448:TE.vtyp 40448%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,32) 40448%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40450 ?type_40449 in T. exact T.
Qed.
Lemma value_40448:Store.acc 40448%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=(extract 6 2 word)++(extract 12 12 word).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,32) 40448%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40450 type_40449 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40450 value_40449 in Value.
 change(Store.acc 40448%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)((extract 6 2 word)++(extract 12 12 word)))in Value.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 by rewrite -{1}Width low_size.
Qed.
Lemma type_40446:TE.vtyp 40446%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,33) 40446%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40448 in T. exact T.
Qed.
Lemma value_40446:Store.acc 40446%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::((extract 6 2 word)++(extract 12 12 word))!= zeros 6].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,33) 40446%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40448 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40448 in Value.
 change(Store.acc 40446%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq((extract 6 2 word)++(extract 12 12 word))[::false]))in Value.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 rewrite(neq_zero6 _ Width)in Value.
 by case:(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)in Value|-*.
Qed.
Lemma type_40444:TE.vtyp 40444%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,34) 40444%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40447 ?type_40446 in T. exact T.
Qed.
Lemma value_40444:Store.acc 40444%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::((extract 11 7 word)!= zeros 5) && (((extract 6 2 word)++(extract 12 12 word))!= zeros 6)].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,34) 40444%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40447 type_40446 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40447 value_40446 in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*;case:(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)in Value|-*.
Qed.
Lemma type_40486:TE.vtyp 40486%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,89) 40486%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40486:Store.acc 40486%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40486%num 14936%num 11 7 (186,89) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40484:TE.vtyp 40484%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,90) 40484%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40486 in T. exact T.
Qed.
Lemma value_40484:Store.acc 40484%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,90) 40484%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40486 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40486 in Value.
 change(Store.acc 40484%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40430:TE.vtyp 40430%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,59) 40430%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40430:Store.acc 40430%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40430%num 14936%num 11 7 (187,59) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40428:TE.vtyp 40428%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,60) 40428%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40430 in T. exact T.
Qed.
Lemma value_40428:Store.acc 40428%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,60) 40428%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40430 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40430 in Value.
 change(Store.acc 40428%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40457:TE.vtyp 40457%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,17) 40457%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40457:Store.acc 40457%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 12 12 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40457%num 14936%num 12 12 (187,17) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40456:TE.vtyp 40456%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,18) 40456%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40456:Store.acc 40456%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40456%num 14936%num 6 2 (187,18) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40455:TE.vtyp 40455%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,19) 40455%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40457 ?type_40456 in T. exact T.
Qed.
Lemma value_40455:Store.acc 40455%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=(extract 6 2 word)++(extract 12 12 word).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,19) 40455%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40457 type_40456 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40457 value_40456 in Value.
 change(Store.acc 40455%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)((extract 6 2 word)++(extract 12 12 word)))in Value.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 by rewrite -{1}Width low_size.
Qed.
Lemma type_40453:TE.vtyp 40453%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,20) 40453%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40455 in T. exact T.
Qed.
Lemma value_40453:Store.acc 40453%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::((extract 6 2 word)++(extract 12 12 word))!= zeros 6].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,20) 40453%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40455 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40455 in Value.
 change(Store.acc 40453%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq((extract 6 2 word)++(extract 12 12 word))[::false]))in Value.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 rewrite(neq_zero6 _ Width)in Value.
 by case:(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)in Value|-*.
Qed.
Lemma type_40442:TE.vtyp 40442%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,42) 40442%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40442:Store.acc 40442%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40442%num 14936%num 11 7 (187,42) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40440:TE.vtyp 40440%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,43) 40440%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40442 in T. exact T.
Qed.
Lemma value_40440:Store.acc 40440%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,43) 40440%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40442 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40442 in Value.
 change(Store.acc 40440%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40441:TE.vtyp 40441%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,44) 40441%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40441:Store.acc 40441%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40441%num 14936%num 11 7 (187,44) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40439:TE.vtyp 40439%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,45) 40439%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40441 in T. exact T.
Qed.
Lemma value_40439:Store.acc 40439%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= from_nat 5 2].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,45) 40439%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40441 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40441 in Value.
 change(Store.acc 40439%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false;true]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_two5 _ Width)in Value.
 by case:((extract 11 7 word)!= from_nat 5 2)in Value|-*.
Qed.
Lemma type_40435:TE.vtyp 40435%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,46) 40435%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40440 ?type_40439 in T. exact T.
Qed.
Lemma value_40435:Store.acc 40435%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::((extract 11 7 word)!= zeros 5) && ((extract 11 7 word)!= from_nat 5 2)].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,46) 40435%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40440 type_40439 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40440 value_40439 in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*;case:((extract 11 7 word)!= from_nat 5 2)in Value|-*.
Qed.
Lemma type_40438:TE.vtyp 40438%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,47) 40438%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40438:Store.acc 40438%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 12 12 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40438%num 14936%num 12 12 (187,47) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40437:TE.vtyp 40437%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,48) 40437%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40437:Store.acc 40437%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40437%num 14936%num 6 2 (187,48) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40436:TE.vtyp 40436%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,49) 40436%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40438 ?type_40437 in T. exact T.
Qed.
Lemma value_40436:Store.acc 40436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=(extract 6 2 word)++(extract 12 12 word).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,49) 40436%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40438 type_40437 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40438 value_40437 in Value.
 change(Store.acc 40436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)((extract 6 2 word)++(extract 12 12 word)))in Value.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 by rewrite -{1}Width low_size.
Qed.
Lemma type_40434:TE.vtyp 40434%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,50) 40434%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40436 in T. exact T.
Qed.
Lemma value_40434:Store.acc 40434%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::((extract 6 2 word)++(extract 12 12 word))!= zeros 6].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,50) 40434%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40436 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40436 in Value.
 change(Store.acc 40434%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq((extract 6 2 word)++(extract 12 12 word))[::false]))in Value.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 rewrite(neq_zero6 _ Width)in Value.
 by case:(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)in Value|-*.
Qed.
Lemma type_40432:TE.vtyp 40432%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,51) 40432%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40435 ?type_40434 in T. exact T.
Qed.
Lemma value_40432:Store.acc 40432%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(((extract 11 7 word)!= zeros 5) && ((extract 11 7 word)!= from_nat 5 2)) && (((extract 6 2 word)++(extract 12 12 word))!= zeros 6)].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,51) 40432%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40435 type_40434 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40435 value_40434 in Value.
 by case:(((extract 11 7 word)!= zeros 5) && ((extract 11 7 word)!= from_nat 5 2))in Value|-*;case:(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)in Value|-*.
Qed.
Lemma type_39946:TE.vtyp 39946%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,84) 39946%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_39946:Store.acc 39946%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 12 12 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39946%num 14936%num 12 12 (192,84) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_39945:TE.vtyp 39945%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,85) 39945%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_39945:Store.acc 39945%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39945%num 14936%num 6 2 (192,85) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_39944:TE.vtyp 39944%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,86) 39944%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_39946 ?type_39945 in T. exact T.
Qed.
Lemma value_39944:Store.acc 39944%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=(extract 6 2 word)++(extract 12 12 word).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,86) 39944%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_39946 type_39945 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_39946 value_39945 in Value.
 change(Store.acc 39944%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)((extract 6 2 word)++(extract 12 12 word)))in Value.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 by rewrite -{1}Width low_size.
Qed.
Lemma type_39943:TE.vtyp 39943%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,87) 39943%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_39944 in T. exact T.
Qed.
Lemma value_39943:Store.acc 39943%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::((extract 6 2 word)++(extract 12 12 word))!= zeros 6].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,87) 39943%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_39944 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_39944 in Value.
 change(Store.acc 39943%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq((extract 6 2 word)++(extract 12 12 word))[::false]))in Value.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 rewrite(neq_zero6 _ Width)in Value.
 by case:(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)in Value|-*.
Qed.
Lemma type_39941:TE.vtyp 39941%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,88) 39941%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_39943 in T. exact T.
Qed.
Lemma value_39941:Store.acc 39941%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,88) 39941%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_39943 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_39943 in Value.
 by case:(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)in Value|-*.
Qed.
Lemma type_39963:TE.vtyp 39963%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,65) 39963%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_39963:Store.acc 39963%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 12 12 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39963%num 14936%num 12 12 (192,65) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_39962:TE.vtyp 39962%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,66) 39962%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_39962:Store.acc 39962%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39962%num 14936%num 6 2 (192,66) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_39961:TE.vtyp 39961%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,67) 39961%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_39963 ?type_39962 in T. exact T.
Qed.
Lemma value_39961:Store.acc 39961%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=(extract 6 2 word)++(extract 12 12 word).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,67) 39961%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_39963 type_39962 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_39963 value_39962 in Value.
 change(Store.acc 39961%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)((extract 6 2 word)++(extract 12 12 word)))in Value.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 by rewrite -{1}Width low_size.
Qed.
Lemma type_39960:TE.vtyp 39960%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,68) 39960%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_39961 in T. exact T.
Qed.
Lemma value_39960:Store.acc 39960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::((extract 6 2 word)++(extract 12 12 word))!= zeros 6].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,68) 39960%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_39961 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_39961 in Value.
 change(Store.acc 39960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq((extract 6 2 word)++(extract 12 12 word))[::false]))in Value.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 rewrite(neq_zero6 _ Width)in Value.
 by case:(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)in Value|-*.
Qed.
Lemma type_39958:TE.vtyp 39958%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,69) 39958%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_39960 in T. exact T.
Qed.
Lemma value_39958:Store.acc 39958%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,69) 39958%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_39960 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_39960 in Value.
 by case:(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)in Value|-*.
Qed.
Lemma type_40467:TE.vtyp 40467%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,2) 40467%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40467:Store.acc 40467%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40467%num 14936%num 11 7 (187,2) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40462:TE.vtyp 40462%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,3) 40462%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40467 in T. exact T.
Qed.
Lemma value_40462:Store.acc 40462%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,3) 40462%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40467 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40467 in Value.
 change(Store.acc 40462%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40466:TE.vtyp 40466%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,4) 40466%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40466:Store.acc 40466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 12 12 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40466%num 14936%num 12 12 (187,4) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40465:TE.vtyp 40465%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,5) 40465%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40465:Store.acc 40465%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40465%num 14936%num 6 2 (187,5) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40464:TE.vtyp 40464%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,6) 40464%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40466 ?type_40465 in T. exact T.
Qed.
Lemma value_40464:Store.acc 40464%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=(extract 6 2 word)++(extract 12 12 word).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,6) 40464%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40466 type_40465 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40466 value_40465 in Value.
 change(Store.acc 40464%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)((extract 6 2 word)++(extract 12 12 word)))in Value.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 by rewrite -{1}Width low_size.
Qed.
Lemma type_40463:TE.vtyp 40463%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,7) 40463%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40464 in T. exact T.
Qed.
Lemma value_40463:Store.acc 40463%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::((extract 6 2 word)++(extract 12 12 word))!= zeros 6].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,7) 40463%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40464 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40464 in Value.
 change(Store.acc 40463%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq((extract 6 2 word)++(extract 12 12 word))[::false]))in Value.
 have Width:size((extract 6 2 word)++(extract 12 12 word))= 6 by rewrite size_cat !size_extract.
 rewrite(neq_zero6 _ Width)in Value.
 by case:(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)in Value|-*.
Qed.
Lemma type_40461:TE.vtyp 40461%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,8) 40461%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40463 in T. exact T.
Qed.
Lemma value_40461:Store.acc 40461%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,8) 40461%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40463 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40463 in Value.
 by case:(((extract 6 2 word)++(extract 12 12 word))!= zeros 6)in Value|-*.
Qed.
Lemma type_40459:TE.vtyp 40459%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,9) 40459%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40462 ?type_40461 in T. exact T.
Qed.
Lemma value_40459:Store.acc 40459%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::((extract 11 7 word)!= zeros 5) && ((((extract 6 2 word)++(extract 12 12 word))!= zeros 6))].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,9) 40459%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40462 type_40461 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40462 value_40461 in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*;case:((((extract 6 2 word)++(extract 12 12 word))!= zeros 6))in Value|-*.
Qed.
Lemma type_40692:TE.vtyp 40692%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (184,24) 40692%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40692:Store.acc 40692%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40692%num 14936%num 11 7 (184,24) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40690:TE.vtyp 40690%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (184,25) 40690%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40692 in T. exact T.
Qed.
Lemma value_40690:Store.acc 40690%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (184,25) 40690%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40692 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40692 in Value.
 change(Store.acc 40690%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_41051:TE.vtyp 41051%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (180,121) 41051%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_41051:Store.acc 41051%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 41051%num 14936%num 11 7 (180,121) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_41049:TE.vtyp 41049%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (180,122) 41049%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_41051 in T. exact T.
Qed.
Lemma value_41049:Store.acc 41049%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (180,122) 41049%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_41051 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_41051 in Value.
 change(Store.acc 41049%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40474:TE.vtyp 40474%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,119) 40474%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40474:Store.acc 40474%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40474%num 14936%num 11 7 (186,119) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40472:TE.vtyp 40472%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,120) 40472%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40474 in T. exact T.
Qed.
Lemma value_40472:Store.acc 40472%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,120) 40472%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40474 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40474 in Value.
 change(Store.acc 40472%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40473:TE.vtyp 40473%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,121) 40473%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40473:Store.acc 40473%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40473%num 14936%num 6 2 (186,121) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40471:TE.vtyp 40471%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,122) 40471%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40473 in T. exact T.
Qed.
Lemma value_40471:Store.acc 40471%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 6 2 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,122) 40471%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40473 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40473 in Value.
 change(Store.acc 40471%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 6 2 word)[::false]))in Value.
 have Width:size(extract 6 2 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 6 2 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40469:TE.vtyp 40469%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,123) 40469%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40472 ?type_40471 in T. exact T.
Qed.
Lemma value_40469:Store.acc 40469%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::((extract 11 7 word)!= zeros 5) && ((extract 6 2 word)!= zeros 5)].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,123) 40469%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40472 type_40471 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40472 value_40471 in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*;case:((extract 6 2 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40481:TE.vtyp 40481%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,108) 40481%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40481:Store.acc 40481%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40481%num 14936%num 11 7 (186,108) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40479:TE.vtyp 40479%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,109) 40479%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40481 in T. exact T.
Qed.
Lemma value_40479:Store.acc 40479%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,109) 40479%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40481 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40481 in Value.
 change(Store.acc 40479%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40480:TE.vtyp 40480%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,110) 40480%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40480:Store.acc 40480%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40480%num 14936%num 6 2 (186,110) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40478:TE.vtyp 40478%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,111) 40478%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40480 in T. exact T.
Qed.
Lemma value_40478:Store.acc 40478%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 6 2 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,111) 40478%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40480 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40480 in Value.
 change(Store.acc 40478%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 6 2 word)[::false]))in Value.
 have Width:size(extract 6 2 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 6 2 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40476:TE.vtyp 40476%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,112) 40476%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40479 ?type_40478 in T. exact T.
Qed.
Lemma value_40476:Store.acc 40476%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::((extract 11 7 word)!= zeros 5) && ((extract 6 2 word)!= zeros 5)].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (186,112) 40476%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40479 type_40478 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40479 value_40478 in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*;case:((extract 6 2 word)!= zeros 5)in Value|-*.
Qed.
End Actual.
End ReferenceCLegalityNodes.
