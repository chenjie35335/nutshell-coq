From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceJALRGuardExclusion ReferenceJALRInstructionFields ReferenceBitwiseImmediatePaths ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics.
From NutProof Require ReferenceBranchGuardExclusion ReferenceBranchInstructionFields ReferenceBranchSelection.

From NutProof Require ReferenceBranchPayloadBindings ReferenceRFStandardSourceLeaves.

From NutProof Require ReferenceBranchPayloadSlices ReferenceBranchImmediateSelection DUTImmediatePayloadFormats DUTImmediatePayloadExpressions ImmediatePayloadNodeSemantics ImmediateExtensionSemantics.

Module ReferenceBranchImmediate.
Module B:=ReferenceBranchPayloadBindings.ReferenceBranchPayloadBindings.
Module S:=ReferenceBranchPayloadSlices.ReferenceBranchPayloadSlices.
Module Sel:=ReferenceBranchImmediateSelection.ReferenceBranchImmediateSelection.
Module I:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.
Module R:=ReferenceBranchSelection.ReferenceBranchSelection.
Module U:=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module E:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.
Definition payload n:VarOrder.T:=nth 0%num[::39559%num;39569%num;39576%num;39590%num;39583%num;39597%num]n.
Lemma normal_b_width word:size(U.normal_b word)= 64.
Proof. rewrite -U.normal_b_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50205 word). Qed.
Lemma normal_b_low32 word:U.normal_b(low 32 word)=U.normal_b word.
Proof.
 rewrite /U.normal_b /U.normal_b_payload.
 rewrite(E.extract_low 11 8 32 word Logic.eq_refl)(E.extract_low 30 25 32 word Logic.eq_refl)(E.extract_low 7 7 32 word Logic.eq_refl)(E.extract_low 31 31 32 word Logic.eq_refl). reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.pending TE.vtyp Store.acc.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Ltac field:=apply B.field_type;cbn[B.fields List.In];tauto.
Lemma cat_39567:Store.acc 39567%num(A.lane_store view)=C.fit(Fuint 2)(cat (Store.acc 39545%num(A.lane_store view))(Store.acc 39568%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(196,4)39567%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39568%num(V.view_types view)=Fuint 1 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39545%num(V.view_types view)=Fuint 1 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39564:Store.acc 39564%num(A.lane_store view)=C.fit(Fuint 8)(cat (Store.acc 39566%num(A.lane_store view))(Store.acc 39567%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(196,5)39564%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39567%num(V.view_types view)=Fuint 2 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39566%num(V.view_types view)=Fuint 6 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39563:Store.acc 39563%num(A.lane_store view)=C.fit(Fuint 5)(cat (nseq 1 false)(Store.acc 39565%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(196,6)39563%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39565%num(V.view_types view)=Fuint 4 by field.
 rewrite TL in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39559:Store.acc 39559%num(A.lane_store view)=C.fit(Fuint 13)(cat (Store.acc 39563%num(A.lane_store view))(Store.acc 39564%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(196,7)39559%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39564%num(V.view_types view)=Fuint 8 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39563%num(V.view_types view)=Fuint 5 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39575:Store.acc 39575%num(A.lane_store view)=C.fit(Fuint 2)(cat (Store.acc 39545%num(A.lane_store view))(Store.acc 39568%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,124)39575%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39568%num(V.view_types view)=Fuint 1 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39545%num(V.view_types view)=Fuint 1 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39574:Store.acc 39574%num(A.lane_store view)=C.fit(Fuint 8)(cat (Store.acc 39566%num(A.lane_store view))(Store.acc 39575%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,125)39574%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39575%num(V.view_types view)=Fuint 2 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39566%num(V.view_types view)=Fuint 6 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39573:Store.acc 39573%num(A.lane_store view)=C.fit(Fuint 5)(cat (nseq 1 false)(Store.acc 39565%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,126)39573%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39565%num(V.view_types view)=Fuint 4 by field.
 rewrite TL in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39569:Store.acc 39569%num(A.lane_store view)=C.fit(Fuint 13)(cat (Store.acc 39573%num(A.lane_store view))(Store.acc 39574%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,127)39569%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39574%num(V.view_types view)=Fuint 8 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39573%num(V.view_types view)=Fuint 5 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39582:Store.acc 39582%num(A.lane_store view)=C.fit(Fuint 2)(cat (Store.acc 39545%num(A.lane_store view))(Store.acc 39568%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,116)39582%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39568%num(V.view_types view)=Fuint 1 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39545%num(V.view_types view)=Fuint 1 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39581:Store.acc 39581%num(A.lane_store view)=C.fit(Fuint 8)(cat (Store.acc 39566%num(A.lane_store view))(Store.acc 39582%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,117)39581%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39582%num(V.view_types view)=Fuint 2 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39566%num(V.view_types view)=Fuint 6 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39580:Store.acc 39580%num(A.lane_store view)=C.fit(Fuint 5)(cat (nseq 1 false)(Store.acc 39565%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,118)39580%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39565%num(V.view_types view)=Fuint 4 by field.
 rewrite TL in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39576:Store.acc 39576%num(A.lane_store view)=C.fit(Fuint 13)(cat (Store.acc 39580%num(A.lane_store view))(Store.acc 39581%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,119)39576%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39581%num(V.view_types view)=Fuint 8 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39580%num(V.view_types view)=Fuint 5 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39596:Store.acc 39596%num(A.lane_store view)=C.fit(Fuint 2)(cat (Store.acc 39545%num(A.lane_store view))(Store.acc 39568%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,100)39596%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39568%num(V.view_types view)=Fuint 1 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39545%num(V.view_types view)=Fuint 1 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39595:Store.acc 39595%num(A.lane_store view)=C.fit(Fuint 8)(cat (Store.acc 39566%num(A.lane_store view))(Store.acc 39596%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,101)39595%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39596%num(V.view_types view)=Fuint 2 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39566%num(V.view_types view)=Fuint 6 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39594:Store.acc 39594%num(A.lane_store view)=C.fit(Fuint 5)(cat (nseq 1 false)(Store.acc 39565%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,102)39594%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39565%num(V.view_types view)=Fuint 4 by field.
 rewrite TL in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39590:Store.acc 39590%num(A.lane_store view)=C.fit(Fuint 13)(cat (Store.acc 39594%num(A.lane_store view))(Store.acc 39595%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,103)39590%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39595%num(V.view_types view)=Fuint 8 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39594%num(V.view_types view)=Fuint 5 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39589:Store.acc 39589%num(A.lane_store view)=C.fit(Fuint 2)(cat (Store.acc 39545%num(A.lane_store view))(Store.acc 39568%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,108)39589%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39568%num(V.view_types view)=Fuint 1 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39545%num(V.view_types view)=Fuint 1 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39588:Store.acc 39588%num(A.lane_store view)=C.fit(Fuint 8)(cat (Store.acc 39566%num(A.lane_store view))(Store.acc 39589%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,109)39588%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39589%num(V.view_types view)=Fuint 2 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39566%num(V.view_types view)=Fuint 6 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39587:Store.acc 39587%num(A.lane_store view)=C.fit(Fuint 5)(cat (nseq 1 false)(Store.acc 39565%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,110)39587%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39565%num(V.view_types view)=Fuint 4 by field.
 rewrite TL in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39583:Store.acc 39583%num(A.lane_store view)=C.fit(Fuint 13)(cat (Store.acc 39587%num(A.lane_store view))(Store.acc 39588%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,111)39583%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39588%num(V.view_types view)=Fuint 8 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39587%num(V.view_types view)=Fuint 5 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39622:Store.acc 39622%num(A.lane_store view)=C.fit(Fuint 2)(cat (Store.acc 39545%num(A.lane_store view))(Store.acc 39568%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,64)39622%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39568%num(V.view_types view)=Fuint 1 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39545%num(V.view_types view)=Fuint 1 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39602:Store.acc 39602%num(A.lane_store view)=C.fit(Fuint 8)(cat (Store.acc 39566%num(A.lane_store view))(Store.acc 39622%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,79)39602%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39622%num(V.view_types view)=Fuint 2 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39566%num(V.view_types view)=Fuint 6 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39601:Store.acc 39601%num(A.lane_store view)=C.fit(Fuint 5)(cat (nseq 1 false)(Store.acc 39565%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,94)39601%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39565%num(V.view_types view)=Fuint 4 by field.
 rewrite TL in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma cat_39597:Store.acc 39597%num(A.lane_store view)=C.fit(Fuint 13)(cat (Store.acc 39601%num(A.lane_store view))(Store.acc 39602%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,95)39597%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have TL:TE.vtyp 39602%num(V.view_types view)=Fuint 8 by field.
 rewrite TL in Value.
 have TR:TE.vtyp 39601%num(V.view_types view)=Fuint 5 by field.
 rewrite TR in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 exact Value.
Qed.
Lemma payload_0:is_zero(Store.acc 32868%num(A.lane_store view))=false ->Store.acc 39559%num(A.lane_store view)=U.normal_b_payload(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have V39567:Store.acc 39567%num(A.lane_store view)=(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39567
   (S.selected_39568 view 0 Logic.eq_refl Active)
   (S.selected_39545 view 0 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39564:Store.acc 39564%num(A.lane_store view)=(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))).
 { rewrite cat_39564
   V39567
   (S.selected_39566 view 0 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39563:Store.acc 39563%num(A.lane_store view)=(cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39563
   (S.selected_39565 view 0 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39559:Store.acc 39559%num(A.lane_store view)=(cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))).
 { rewrite cat_39559
   V39564
   V39563.
   apply P.fit_at_width.
   rewrite (size_cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))) (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 exact V39559.
Qed.
Lemma payload_1:is_zero(Store.acc 32843%num(A.lane_store view))=false ->Store.acc 39569%num(A.lane_store view)=U.normal_b_payload(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have V39575:Store.acc 39575%num(A.lane_store view)=(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39575
   (S.selected_39568 view 1 Logic.eq_refl Active)
   (S.selected_39545 view 1 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39574:Store.acc 39574%num(A.lane_store view)=(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))).
 { rewrite cat_39574
   V39575
   (S.selected_39566 view 1 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39573:Store.acc 39573%num(A.lane_store view)=(cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39573
   (S.selected_39565 view 1 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39569:Store.acc 39569%num(A.lane_store view)=(cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))).
 { rewrite cat_39569
   V39574
   V39573.
   apply P.fit_at_width.
   rewrite (size_cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))) (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 exact V39569.
Qed.
Lemma payload_2:is_zero(Store.acc 32818%num(A.lane_store view))=false ->Store.acc 39576%num(A.lane_store view)=U.normal_b_payload(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have V39582:Store.acc 39582%num(A.lane_store view)=(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39582
   (S.selected_39568 view 2 Logic.eq_refl Active)
   (S.selected_39545 view 2 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39581:Store.acc 39581%num(A.lane_store view)=(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))).
 { rewrite cat_39581
   V39582
   (S.selected_39566 view 2 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39580:Store.acc 39580%num(A.lane_store view)=(cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39580
   (S.selected_39565 view 2 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39576:Store.acc 39576%num(A.lane_store view)=(cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))).
 { rewrite cat_39576
   V39581
   V39580.
   apply P.fit_at_width.
   rewrite (size_cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))) (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 exact V39576.
Qed.
Lemma payload_3:is_zero(Store.acc 32768%num(A.lane_store view))=false ->Store.acc 39590%num(A.lane_store view)=U.normal_b_payload(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have V39596:Store.acc 39596%num(A.lane_store view)=(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39596
   (S.selected_39568 view 3 Logic.eq_refl Active)
   (S.selected_39545 view 3 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39595:Store.acc 39595%num(A.lane_store view)=(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))).
 { rewrite cat_39595
   V39596
   (S.selected_39566 view 3 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39594:Store.acc 39594%num(A.lane_store view)=(cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39594
   (S.selected_39565 view 3 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39590:Store.acc 39590%num(A.lane_store view)=(cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))).
 { rewrite cat_39590
   V39595
   V39594.
   apply P.fit_at_width.
   rewrite (size_cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))) (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 exact V39590.
Qed.
Lemma payload_4:is_zero(Store.acc 32793%num(A.lane_store view))=false ->Store.acc 39583%num(A.lane_store view)=U.normal_b_payload(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have V39589:Store.acc 39589%num(A.lane_store view)=(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39589
   (S.selected_39568 view 4 Logic.eq_refl Active)
   (S.selected_39545 view 4 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39588:Store.acc 39588%num(A.lane_store view)=(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))).
 { rewrite cat_39588
   V39589
   (S.selected_39566 view 4 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39587:Store.acc 39587%num(A.lane_store view)=(cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39587
   (S.selected_39565 view 4 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39583:Store.acc 39583%num(A.lane_store view)=(cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))).
 { rewrite cat_39583
   V39588
   V39587.
   apply P.fit_at_width.
   rewrite (size_cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))) (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 exact V39583.
Qed.
Lemma payload_5:is_zero(Store.acc 32743%num(A.lane_store view))=false ->Store.acc 39597%num(A.lane_store view)=U.normal_b_payload(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have V39622:Store.acc 39622%num(A.lane_store view)=(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39622
   (S.selected_39568 view 5 Logic.eq_refl Active)
   (S.selected_39545 view 5 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39602:Store.acc 39602%num(A.lane_store view)=(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))).
 { rewrite cat_39602
   V39622
   (S.selected_39566 view 5 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39601:Store.acc 39601%num(A.lane_store view)=(cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))).
 { rewrite cat_39601
   (S.selected_39565 view 5 Logic.eq_refl Active).
   apply P.fit_at_width.
   rewrite (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 have V39597:Store.acc 39597%num(A.lane_store view)=(cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))).
 { rewrite cat_39597
   V39602
   V39601.
   apply P.fit_at_width.
   rewrite (size_cat (cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view))))(cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))))) (size_cat (nseq 1 false)(extract 11 8(Store.acc 14936%num(A.lane_store view)))) (size_cat (extract 30 25(Store.acc 14936%num(A.lane_store view)))(cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view))))) (size_cat (extract 7 7(Store.acc 14936%num(A.lane_store view)))(extract 31 31(Store.acc 14936%num(A.lane_store view)))) ?size_nseq !size_extract. reflexivity.
 }
 exact V39597.
Qed.
Theorem actual_payload n:n<6 ->is_zero(Store.acc(R.guard n)(A.lane_store view))=false ->Store.acc(payload n)(A.lane_store view)=U.normal_b_payload(Store.acc 14936%num(A.lane_store view)).
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact payload_0.
 - exact payload_1.
 - exact payload_2.
 - exact payload_3.
 - exact payload_4.
 - exact payload_5.
Qed.
Lemma leaf_0:Store.acc 39464%num(A.lane_store view)=sext 51(Store.acc 39559%num(A.lane_store view)).
Proof.
 have EqPad:=M.equation view(196,10)39560%num _ Logic.eq_refl Logic.eq_refl.
 have[PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::]_ _ 39560%num 39561%num 51(nseq 51 true)(nseq 51 false)(size_nseq _ _)(size_nseq _ _)EqPad.
 have PadWidth:size(Store.acc 39560%num(A.lane_store view))= 51.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39561%num(A.lane_store view)));apply size_nseq. }
 have PayloadType:TE.vtyp 39559%num(V.view_types view)=Fuint 13 by field.
 have[TP VP]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(196,7)39559%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite -TP PayloadType in VP.
 have PayloadWidth:size(Store.acc 39559%num(A.lane_store view))= 13 by rewrite VP P.fit_uint_low size_low.
 have EqCat:=M.equation view(196,11)39464%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39464%num (@Eref VarOrder.T 39560%num)(@Eref VarOrder.T 39559%num)51 13 _ _ Logic.eq_refl Logic.eq_refl PadType PayloadType Logic.eq_refl Logic.eq_refl PadWidth PayloadWidth EqCat.
 rewrite Cat !P.value_ref Padding(E.actual_extract view 39561%num 39562%num 0 0(196,9)Logic.eq_refl Logic.eq_refl)(E.actual_extract view 39562%num 39559%num 12 12(196,8)Logic.eq_refl Logic.eq_refl).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 13 _ PayloadWidth).
Qed.
Lemma leaf_1:Store.acc 39462%num(A.lane_store view)=sext 51(Store.acc 39569%num(A.lane_store view)).
Proof.
 have EqPad:=M.equation view(196,2)39570%num _ Logic.eq_refl Logic.eq_refl.
 have[PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::]_ _ 39570%num 39571%num 51(nseq 51 true)(nseq 51 false)(size_nseq _ _)(size_nseq _ _)EqPad.
 have PadWidth:size(Store.acc 39570%num(A.lane_store view))= 51.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39571%num(A.lane_store view)));apply size_nseq. }
 have PayloadType:TE.vtyp 39569%num(V.view_types view)=Fuint 13 by field.
 have[TP VP]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,127)39569%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite -TP PayloadType in VP.
 have PayloadWidth:size(Store.acc 39569%num(A.lane_store view))= 13 by rewrite VP P.fit_uint_low size_low.
 have EqCat:=M.equation view(196,3)39462%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39462%num (@Eref VarOrder.T 39570%num)(@Eref VarOrder.T 39569%num)51 13 _ _ Logic.eq_refl Logic.eq_refl PadType PayloadType Logic.eq_refl Logic.eq_refl PadWidth PayloadWidth EqCat.
 rewrite Cat !P.value_ref Padding(E.actual_extract view 39571%num 39572%num 0 0(196,1)Logic.eq_refl Logic.eq_refl)(E.actual_extract view 39572%num 39569%num 12 12(196,0)Logic.eq_refl Logic.eq_refl).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 13 _ PayloadWidth).
Qed.
Lemma leaf_2:Store.acc 39460%num(A.lane_store view)=sext 51(Store.acc 39576%num(A.lane_store view)).
Proof.
 have EqPad:=M.equation view(195,122)39577%num _ Logic.eq_refl Logic.eq_refl.
 have[PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::]_ _ 39577%num 39578%num 51(nseq 51 true)(nseq 51 false)(size_nseq _ _)(size_nseq _ _)EqPad.
 have PadWidth:size(Store.acc 39577%num(A.lane_store view))= 51.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39578%num(A.lane_store view)));apply size_nseq. }
 have PayloadType:TE.vtyp 39576%num(V.view_types view)=Fuint 13 by field.
 have[TP VP]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,119)39576%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite -TP PayloadType in VP.
 have PayloadWidth:size(Store.acc 39576%num(A.lane_store view))= 13 by rewrite VP P.fit_uint_low size_low.
 have EqCat:=M.equation view(195,123)39460%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39460%num (@Eref VarOrder.T 39577%num)(@Eref VarOrder.T 39576%num)51 13 _ _ Logic.eq_refl Logic.eq_refl PadType PayloadType Logic.eq_refl Logic.eq_refl PadWidth PayloadWidth EqCat.
 rewrite Cat !P.value_ref Padding(E.actual_extract view 39578%num 39579%num 0 0(195,121)Logic.eq_refl Logic.eq_refl)(E.actual_extract view 39579%num 39576%num 12 12(195,120)Logic.eq_refl Logic.eq_refl).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 13 _ PayloadWidth).
Qed.
Lemma leaf_3:Store.acc 39456%num(A.lane_store view)=sext 51(Store.acc 39590%num(A.lane_store view)).
Proof.
 have EqPad:=M.equation view(195,106)39591%num _ Logic.eq_refl Logic.eq_refl.
 have[PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::]_ _ 39591%num 39592%num 51(nseq 51 true)(nseq 51 false)(size_nseq _ _)(size_nseq _ _)EqPad.
 have PadWidth:size(Store.acc 39591%num(A.lane_store view))= 51.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39592%num(A.lane_store view)));apply size_nseq. }
 have PayloadType:TE.vtyp 39590%num(V.view_types view)=Fuint 13 by field.
 have[TP VP]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,103)39590%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite -TP PayloadType in VP.
 have PayloadWidth:size(Store.acc 39590%num(A.lane_store view))= 13 by rewrite VP P.fit_uint_low size_low.
 have EqCat:=M.equation view(195,107)39456%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39456%num (@Eref VarOrder.T 39591%num)(@Eref VarOrder.T 39590%num)51 13 _ _ Logic.eq_refl Logic.eq_refl PadType PayloadType Logic.eq_refl Logic.eq_refl PadWidth PayloadWidth EqCat.
 rewrite Cat !P.value_ref Padding(E.actual_extract view 39592%num 39593%num 0 0(195,105)Logic.eq_refl Logic.eq_refl)(E.actual_extract view 39593%num 39590%num 12 12(195,104)Logic.eq_refl Logic.eq_refl).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 13 _ PayloadWidth).
Qed.
Lemma leaf_4:Store.acc 39458%num(A.lane_store view)=sext 51(Store.acc 39583%num(A.lane_store view)).
Proof.
 have EqPad:=M.equation view(195,114)39584%num _ Logic.eq_refl Logic.eq_refl.
 have[PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::]_ _ 39584%num 39585%num 51(nseq 51 true)(nseq 51 false)(size_nseq _ _)(size_nseq _ _)EqPad.
 have PadWidth:size(Store.acc 39584%num(A.lane_store view))= 51.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39585%num(A.lane_store view)));apply size_nseq. }
 have PayloadType:TE.vtyp 39583%num(V.view_types view)=Fuint 13 by field.
 have[TP VP]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,111)39583%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite -TP PayloadType in VP.
 have PayloadWidth:size(Store.acc 39583%num(A.lane_store view))= 13 by rewrite VP P.fit_uint_low size_low.
 have EqCat:=M.equation view(195,115)39458%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39458%num (@Eref VarOrder.T 39584%num)(@Eref VarOrder.T 39583%num)51 13 _ _ Logic.eq_refl Logic.eq_refl PadType PayloadType Logic.eq_refl Logic.eq_refl PadWidth PayloadWidth EqCat.
 rewrite Cat !P.value_ref Padding(E.actual_extract view 39585%num 39586%num 0 0(195,113)Logic.eq_refl Logic.eq_refl)(E.actual_extract view 39586%num 39583%num 12 12(195,112)Logic.eq_refl Logic.eq_refl).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 13 _ PayloadWidth).
Qed.
Lemma leaf_5:Store.acc 39454%num(A.lane_store view)=sext 51(Store.acc 39597%num(A.lane_store view)).
Proof.
 have EqPad:=M.equation view(195,98)39598%num _ Logic.eq_refl Logic.eq_refl.
 have[PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::]_ _ 39598%num 39599%num 51(nseq 51 true)(nseq 51 false)(size_nseq _ _)(size_nseq _ _)EqPad.
 have PadWidth:size(Store.acc 39598%num(A.lane_store view))= 51.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39599%num(A.lane_store view)));apply size_nseq. }
 have PayloadType:TE.vtyp 39597%num(V.view_types view)=Fuint 13 by field.
 have[TP VP]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(195,95)39597%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite -TP PayloadType in VP.
 have PayloadWidth:size(Store.acc 39597%num(A.lane_store view))= 13 by rewrite VP P.fit_uint_low size_low.
 have EqCat:=M.equation view(195,99)39454%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 39454%num (@Eref VarOrder.T 39598%num)(@Eref VarOrder.T 39597%num)51 13 _ _ Logic.eq_refl Logic.eq_refl PadType PayloadType Logic.eq_refl Logic.eq_refl PadWidth PayloadWidth EqCat.
 rewrite Cat !P.value_ref Padding(E.actual_extract view 39599%num 39600%num 0 0(195,97)Logic.eq_refl Logic.eq_refl)(E.actual_extract view 39600%num 39597%num 12 12(195,96)Logic.eq_refl Logic.eq_refl).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 13 _ PayloadWidth).
Qed.
Theorem actual_leaf n:n<6 ->Store.acc(Sel.leaf n)(A.lane_store view)=sext 51(Store.acc(payload n)(A.lane_store view)).
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact leaf_0.
 - exact leaf_1.
 - exact leaf_2.
 - exact leaf_3.
 - exact leaf_4.
 - exact leaf_5.
Qed.
Theorem actual_immediate n:n<6 ->is_zero(Store.acc(R.guard n)(A.lane_store view))=false ->Store.acc 23896%num(A.lane_store view)=U.normal_b(Store.acc 9773%num(A.lane_store view)).
Proof.
 move=>Bound Active.
 have[Valid[Original Decode]]:=I.active_instruction view n Bound Active.
 rewrite(Sel.actual_immediate_leaf view n Bound Active)(actual_leaf n Bound)(actual_payload n Bound Active).
 change(C.fit(Fuint 64)(U.normal_b(Store.acc 14936%num(A.lane_store view)))=U.normal_b(Store.acc 9773%num(A.lane_store view))).
 rewrite(P.fit_at_width 64 _ (normal_b_width _))Decode normal_b_low32. reflexivity.
Qed.
End Actual.
Print Assumptions actual_immediate.
End ReferenceBranchImmediate.
