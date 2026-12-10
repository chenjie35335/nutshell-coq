From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MisaSelectedImmediateControl MisaRegisterAddressBindings.
From NutProof Require MisaReferenceActualChoice ReferenceMULGuardExclusion CSRReferenceDestination CSRReferenceAddressFields CSRReferenceSourceIndex DecoderMaskProjection DUTBitwiseFunctionSelection UIntLiteralComparison MisaReferenceNextBindings ReferenceMscratchReadTypes ParameterizedRFTransitionCone.
Module MisaSelectedRegisterControl.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module G:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Lemma RW_14662 store:S.choice_14662 store<>Some S.RW.
Proof. discriminate. Qed.
Lemma RW_20545 store:S.choice_20545 store=Some S.RW ->True.
Proof. by move=>_. Qed.
Lemma RW_20095 store:S.choice_20095 store=Some S.RW ->is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_20095. case Gate:(is_zero(Store.acc 20546%num store)).
 - move=>Bad;exfalso;exact(RW_14662 store Bad).
 - move=>Selected. reflexivity. Qed.
Lemma RW_20037 store:S.choice_20037 store=Some S.RW ->is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_20037. case:(is_zero(Store.acc 20071%num store));[move=>Bad;exfalso;exact(RW_14662 store Bad)|exact(RW_20095 store)]. Qed.
Lemma RW_19943 store:S.choice_19943 store=Some S.RW ->is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_19943. case:(is_zero(Store.acc 20013%num store));[move=>Bad;exfalso;exact(RW_14662 store Bad)|exact(RW_20037 store)]. Qed.
Lemma RW_19039 store:S.choice_19039 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_19039. case Gate:(is_zero(Store.acc 19917%num store)).
 - move=>Bad;exfalso;exact(RW_14662 store Bad).
 - move=>Selected. exact(conj Logic.eq_refl(RW_19943 store Selected)). Qed.
Lemma RW_19641 store:S.choice_19641 store<>Some S.RW.
Proof. discriminate. Qed.
Lemma RW_19218 store:S.choice_19218 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_19218. case:(is_zero(Store.acc 19642%num store));[exact(RW_19039 store)|move=>Bad;exfalso;exact(RW_19641 store Bad)]. Qed.
Lemma RW_19192 store:S.choice_19192 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_19192. case:(is_zero(Store.acc 19194%num store));[exact(RW_19039 store)|exact(RW_19218 store)]. Qed.
Lemma RW_19134 store:S.choice_19134 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_19134. case:(is_zero(Store.acc 19168%num store));[exact(RW_19039 store)|exact(RW_19192 store)]. Qed.
Lemma RW_19040 store:S.choice_19040 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_19040. case:(is_zero(Store.acc 19110%num store));[exact(RW_19039 store)|exact(RW_19134 store)]. Qed.
Lemma RW_18113 store:S.choice_18113 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_18113. case:(is_zero(Store.acc 18992%num store));[exact(RW_19039 store)|exact(RW_19040 store)]. Qed.
Lemma RW_18715 store:S.choice_18715 store<>Some S.RW.
Proof. discriminate. Qed.
Lemma RW_18292 store:S.choice_18292 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_18292. case:(is_zero(Store.acc 18716%num store));[exact(RW_18113 store)|move=>Bad;exfalso;exact(RW_18715 store Bad)]. Qed.
Lemma RW_18266 store:S.choice_18266 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_18266. case:(is_zero(Store.acc 18268%num store));[exact(RW_18113 store)|exact(RW_18292 store)]. Qed.
Lemma RW_18208 store:S.choice_18208 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_18208. case:(is_zero(Store.acc 18242%num store));[exact(RW_18113 store)|exact(RW_18266 store)]. Qed.
Lemma RW_18114 store:S.choice_18114 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_18114. case:(is_zero(Store.acc 18184%num store));[exact(RW_18113 store)|exact(RW_18208 store)]. Qed.
Lemma RW_17180 store:S.choice_17180 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_17180. case:(is_zero(Store.acc 18066%num store));[exact(RW_18113 store)|exact(RW_18114 store)]. Qed.
Lemma RW_17756 store:S.choice_17756 store<>Some S.RW.
Proof. discriminate. Qed.
Lemma RW_17333 store:S.choice_17333 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_17333. case:(is_zero(Store.acc 17757%num store));[exact(RW_17180 store)|move=>Bad;exfalso;exact(RW_17756 store Bad)]. Qed.
Lemma RW_17275 store:S.choice_17275 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_17275. case:(is_zero(Store.acc 17309%num store));[exact(RW_17180 store)|exact(RW_17333 store)]. Qed.
Lemma RW_17181 store:S.choice_17181 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_17181. case:(is_zero(Store.acc 17251%num store));[exact(RW_17180 store)|exact(RW_17275 store)]. Qed.
Lemma RW_16254 store:S.choice_16254 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_16254. case:(is_zero(Store.acc 17133%num store));[exact(RW_17180 store)|exact(RW_17181 store)]. Qed.
Lemma RW_16856 store:S.choice_16856 store<>Some S.RW.
Proof. discriminate. Qed.
Lemma RW_16433 store:S.choice_16433 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_16433. case:(is_zero(Store.acc 16857%num store));[exact(RW_16254 store)|move=>Bad;exfalso;exact(RW_16856 store Bad)]. Qed.
Lemma RW_16407 store:S.choice_16407 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_16407. case:(is_zero(Store.acc 16409%num store));[exact(RW_16254 store)|exact(RW_16433 store)]. Qed.
Lemma RW_16349 store:S.choice_16349 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_16349. case:(is_zero(Store.acc 16383%num store));[exact(RW_16254 store)|exact(RW_16407 store)]. Qed.
Lemma RW_16255 store:S.choice_16255 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_16255. case:(is_zero(Store.acc 16325%num store));[exact(RW_16254 store)|exact(RW_16349 store)]. Qed.
Lemma RW_15323 store:S.choice_15323 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_15323. case:(is_zero(Store.acc 16207%num store));[exact(RW_16254 store)|exact(RW_16255 store)]. Qed.
Lemma RW_15927 store:S.choice_15927 store<>Some S.RW.
Proof. discriminate. Qed.
Lemma RW_15503 store:S.choice_15503 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_15503. case:(is_zero(Store.acc 15928%num store));[exact(RW_15323 store)|move=>Bad;exfalso;exact(RW_15927 store Bad)]. Qed.
Lemma RW_15477 store:S.choice_15477 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_15477. case:(is_zero(Store.acc 15479%num store));[exact(RW_15323 store)|exact(RW_15503 store)]. Qed.
Lemma RW_15419 store:S.choice_15419 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_15419. case:(is_zero(Store.acc 15453%num store));[exact(RW_15323 store)|exact(RW_15477 store)]. Qed.
Lemma RW_15324 store:S.choice_15324 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_15324. case:(is_zero(Store.acc 15395%num store));[exact(RW_15323 store)|exact(RW_15419 store)]. Qed.
Lemma RW_14663 store:S.choice_14663 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_14663. case:(is_zero(Store.acc 15276%num store));[exact(RW_15323 store)|exact(RW_15324 store)]. Qed.
Lemma RW_14580 store:S.choice_14580 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_14580. case:(is_zero(Store.acc 9772%num store));[move=>Bad;exfalso;exact(RW_14662 store Bad)|exact(RW_14663 store)]. Qed.
Lemma RW_10205 store:S.choice_10205 store=Some S.RW ->is_zero(Store.acc 19917%num store)=false /\ is_zero(Store.acc 20546%num store)=false.
Proof. unfold S.choice_10205. exact(RW_14580 store). Qed.
Lemma guard_rw_pattern {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 19917%num(A.lane_store view))=false ->D.pattern 1(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have Match:=G.selected_pattern B.row_19917 view ltac:(unfold B.all_rows;do 15 right;left;reflexivity)Active.
 have Mask:D.mask=zext 32(G.mask32 B.row_19917)by vm_compute;reflexivity.
 have Literal:D.literal 1=zext 32(G.literal32 B.row_19917)by vm_compute;reflexivity.
 have LowMask:low 64 D.mask=D.mask by vm_compute;reflexivity.
 have Width:size(G.mask32 B.row_19917)=32 by vm_compute;reflexivity.
 unfold D.pattern. apply/eqP. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB LowMask Mask.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ Width)Match -Literal. reflexivity.
Qed.
Theorem selected_rw_fields {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 S.choice_10205(A.lane_store view)=Some S.RW ->
 D.pattern 1(Store.acc 14936%num(A.lane_store view)) /\
 is_zero(Store.acc 9772%num(A.lane_store view))=false /\
 Store.acc 14936%num(A.lane_store view)=Store.acc 9773%num(A.lane_store view) /\
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 /\
 Store.acc 21679%num(A.lane_store view)=extract 19 15(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Selected. have[Active AddressActive]:=RW_10205 _ Selected.
 have Pattern:=guard_rw_pattern view Active.
 have Class:List.In 1 D.operations by cbn[D.operations List.In];tauto.
 have[Valid[Unblocked Decode]]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction view 1 Class Pattern.
 have AddressField:=CSRReferenceAddressFields.CSRReferenceAddressFields.actual_address view 1 Class Pattern.
 have Width:size(Store.acc 15513%num(A.lane_store view)) = 12 by rewrite AddressField size_extract.
 have Typ:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view 15513%num ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity).
 have Node:=V.view_nodes view 20546%num _ ltac:(apply MisaRegisterAddressBindings.MisaRegisterAddressBindings.pending;unfold MisaRegisterAddressBindings.MisaRegisterAddressBindings.statements;do 0 right;left;reflexivity).
 have[_ Saved]:=P.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite(MisaSelectedImmediateControl.MisaSelectedImmediateControl.reference_literal_comparison 15513%num 12 [::true;false;false;false;false;false;false;false;true;true;false;false](from_nat 12 769)(A.lane_store view)(V.view_types view)Typ Width ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 change(Store.acc 20546%num(A.lane_store view)=[::Store.acc 15513%num(A.lane_store view)==from_nat 12 769])in Saved.
 have Address:Store.acc 15513%num(A.lane_store view)=from_nat 12 769.
 { case Equal:(Store.acc 15513%num(A.lane_store view)==from_nat 12 769)in Saved;first exact(eqP Equal).
   rewrite Saved in AddressActive. discriminate AddressActive. }
 have Index:=CSRReferenceSourceIndex.CSRReferenceSourceIndex.actual_csr_index view 1 Class Pattern.
 rewrite Valid in Index. exact(conj Pattern(conj Valid(conj Decode(conj Address Index)))).
Qed.
Lemma RS_14662 store:S.choice_14662 store<>Some S.RS.
Proof. discriminate. Qed.
Lemma RS_20545 store:S.choice_20545 store<>Some S.RS.
Proof. discriminate. Qed.
Lemma RS_20095 store:S.choice_20095 store<>Some S.RS.
Proof. unfold S.choice_20095. case:(is_zero(Store.acc 20546%num store));[exact(RS_14662 store)|exact(RS_20545 store)]. Qed.
Lemma RS_20037 store:S.choice_20037 store<>Some S.RS.
Proof. unfold S.choice_20037. case:(is_zero(Store.acc 20071%num store));[exact(RS_14662 store)|exact(RS_20095 store)]. Qed.
Lemma RS_19943 store:S.choice_19943 store<>Some S.RS.
Proof. unfold S.choice_19943. case:(is_zero(Store.acc 20013%num store));[exact(RS_14662 store)|exact(RS_20037 store)]. Qed.
Lemma RS_19039 store:S.choice_19039 store<>Some S.RS.
Proof. unfold S.choice_19039. case:(is_zero(Store.acc 19917%num store));[exact(RS_14662 store)|exact(RS_19943 store)]. Qed.
Lemma RS_19641 store:S.choice_19641 store=Some S.RS ->True.
Proof. by move=>_. Qed.
Lemma RS_19218 store:S.choice_19218 store=Some S.RS ->is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_19218. case Gate:(is_zero(Store.acc 19642%num store)).
 - move=>Bad;exfalso;exact(RS_19039 store Bad).
 - move=>Selected. reflexivity. Qed.
Lemma RS_19192 store:S.choice_19192 store=Some S.RS ->is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_19192. case:(is_zero(Store.acc 19194%num store));[move=>Bad;exfalso;exact(RS_19039 store Bad)|exact(RS_19218 store)]. Qed.
Lemma RS_19134 store:S.choice_19134 store=Some S.RS ->is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_19134. case:(is_zero(Store.acc 19168%num store));[move=>Bad;exfalso;exact(RS_19039 store Bad)|exact(RS_19192 store)]. Qed.
Lemma RS_19040 store:S.choice_19040 store=Some S.RS ->is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_19040. case:(is_zero(Store.acc 19110%num store));[move=>Bad;exfalso;exact(RS_19039 store Bad)|exact(RS_19134 store)]. Qed.
Lemma RS_18113 store:S.choice_18113 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_18113. case Gate:(is_zero(Store.acc 18992%num store)).
 - move=>Bad;exfalso;exact(RS_19039 store Bad).
 - move=>Selected. exact(conj Logic.eq_refl(RS_19040 store Selected)). Qed.
Lemma RS_18715 store:S.choice_18715 store<>Some S.RS.
Proof. discriminate. Qed.
Lemma RS_18292 store:S.choice_18292 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_18292. case:(is_zero(Store.acc 18716%num store));[exact(RS_18113 store)|move=>Bad;exfalso;exact(RS_18715 store Bad)]. Qed.
Lemma RS_18266 store:S.choice_18266 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_18266. case:(is_zero(Store.acc 18268%num store));[exact(RS_18113 store)|exact(RS_18292 store)]. Qed.
Lemma RS_18208 store:S.choice_18208 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_18208. case:(is_zero(Store.acc 18242%num store));[exact(RS_18113 store)|exact(RS_18266 store)]. Qed.
Lemma RS_18114 store:S.choice_18114 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_18114. case:(is_zero(Store.acc 18184%num store));[exact(RS_18113 store)|exact(RS_18208 store)]. Qed.
Lemma RS_17180 store:S.choice_17180 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_17180. case:(is_zero(Store.acc 18066%num store));[exact(RS_18113 store)|exact(RS_18114 store)]. Qed.
Lemma RS_17756 store:S.choice_17756 store<>Some S.RS.
Proof. discriminate. Qed.
Lemma RS_17333 store:S.choice_17333 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_17333. case:(is_zero(Store.acc 17757%num store));[exact(RS_17180 store)|move=>Bad;exfalso;exact(RS_17756 store Bad)]. Qed.
Lemma RS_17275 store:S.choice_17275 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_17275. case:(is_zero(Store.acc 17309%num store));[exact(RS_17180 store)|exact(RS_17333 store)]. Qed.
Lemma RS_17181 store:S.choice_17181 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_17181. case:(is_zero(Store.acc 17251%num store));[exact(RS_17180 store)|exact(RS_17275 store)]. Qed.
Lemma RS_16254 store:S.choice_16254 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_16254. case:(is_zero(Store.acc 17133%num store));[exact(RS_17180 store)|exact(RS_17181 store)]. Qed.
Lemma RS_16856 store:S.choice_16856 store<>Some S.RS.
Proof. discriminate. Qed.
Lemma RS_16433 store:S.choice_16433 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_16433. case:(is_zero(Store.acc 16857%num store));[exact(RS_16254 store)|move=>Bad;exfalso;exact(RS_16856 store Bad)]. Qed.
Lemma RS_16407 store:S.choice_16407 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_16407. case:(is_zero(Store.acc 16409%num store));[exact(RS_16254 store)|exact(RS_16433 store)]. Qed.
Lemma RS_16349 store:S.choice_16349 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_16349. case:(is_zero(Store.acc 16383%num store));[exact(RS_16254 store)|exact(RS_16407 store)]. Qed.
Lemma RS_16255 store:S.choice_16255 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_16255. case:(is_zero(Store.acc 16325%num store));[exact(RS_16254 store)|exact(RS_16349 store)]. Qed.
Lemma RS_15323 store:S.choice_15323 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_15323. case:(is_zero(Store.acc 16207%num store));[exact(RS_16254 store)|exact(RS_16255 store)]. Qed.
Lemma RS_15927 store:S.choice_15927 store<>Some S.RS.
Proof. discriminate. Qed.
Lemma RS_15503 store:S.choice_15503 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_15503. case:(is_zero(Store.acc 15928%num store));[exact(RS_15323 store)|move=>Bad;exfalso;exact(RS_15927 store Bad)]. Qed.
Lemma RS_15477 store:S.choice_15477 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_15477. case:(is_zero(Store.acc 15479%num store));[exact(RS_15323 store)|exact(RS_15503 store)]. Qed.
Lemma RS_15419 store:S.choice_15419 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_15419. case:(is_zero(Store.acc 15453%num store));[exact(RS_15323 store)|exact(RS_15477 store)]. Qed.
Lemma RS_15324 store:S.choice_15324 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_15324. case:(is_zero(Store.acc 15395%num store));[exact(RS_15323 store)|exact(RS_15419 store)]. Qed.
Lemma RS_14663 store:S.choice_14663 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_14663. case:(is_zero(Store.acc 15276%num store));[exact(RS_15323 store)|exact(RS_15324 store)]. Qed.
Lemma RS_14580 store:S.choice_14580 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_14580. case:(is_zero(Store.acc 9772%num store));[move=>Bad;exfalso;exact(RS_14662 store Bad)|exact(RS_14663 store)]. Qed.
Lemma RS_10205 store:S.choice_10205 store=Some S.RS ->is_zero(Store.acc 18992%num store)=false /\ is_zero(Store.acc 19642%num store)=false.
Proof. unfold S.choice_10205. exact(RS_14580 store). Qed.
Lemma guard_rs_pattern {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 18992%num(A.lane_store view))=false ->D.pattern 2(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have Match:=G.selected_pattern B.row_18992 view ltac:(unfold B.all_rows;do 14 right;left;reflexivity)Active.
 have Mask:D.mask=zext 32(G.mask32 B.row_18992)by vm_compute;reflexivity.
 have Literal:D.literal 2=zext 32(G.literal32 B.row_18992)by vm_compute;reflexivity.
 have LowMask:low 64 D.mask=D.mask by vm_compute;reflexivity.
 have Width:size(G.mask32 B.row_18992)=32 by vm_compute;reflexivity.
 unfold D.pattern. apply/eqP. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB LowMask Mask.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ Width)Match -Literal. reflexivity.
Qed.
Theorem selected_rs_fields {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 S.choice_10205(A.lane_store view)=Some S.RS ->
 D.pattern 2(Store.acc 14936%num(A.lane_store view)) /\
 is_zero(Store.acc 9772%num(A.lane_store view))=false /\
 Store.acc 14936%num(A.lane_store view)=Store.acc 9773%num(A.lane_store view) /\
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 /\
 Store.acc 21679%num(A.lane_store view)=extract 19 15(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Selected. have[Active AddressActive]:=RS_10205 _ Selected.
 have Pattern:=guard_rs_pattern view Active.
 have Class:List.In 2 D.operations by cbn[D.operations List.In];tauto.
 have[Valid[Unblocked Decode]]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction view 2 Class Pattern.
 have AddressField:=CSRReferenceAddressFields.CSRReferenceAddressFields.actual_address view 2 Class Pattern.
 have Width:size(Store.acc 15513%num(A.lane_store view)) = 12 by rewrite AddressField size_extract.
 have Typ:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view 15513%num ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity).
 have Node:=V.view_nodes view 19642%num _ ltac:(apply MisaRegisterAddressBindings.MisaRegisterAddressBindings.pending;unfold MisaRegisterAddressBindings.MisaRegisterAddressBindings.statements;do 1 right;left;reflexivity).
 have[_ Saved]:=P.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite(MisaSelectedImmediateControl.MisaSelectedImmediateControl.reference_literal_comparison 15513%num 12 [::true;false;false;false;false;false;false;false;true;true;false;false](from_nat 12 769)(A.lane_store view)(V.view_types view)Typ Width ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 change(Store.acc 19642%num(A.lane_store view)=[::Store.acc 15513%num(A.lane_store view)==from_nat 12 769])in Saved.
 have Address:Store.acc 15513%num(A.lane_store view)=from_nat 12 769.
 { case Equal:(Store.acc 15513%num(A.lane_store view)==from_nat 12 769)in Saved;first exact(eqP Equal).
   rewrite Saved in AddressActive. discriminate AddressActive. }
 have Index:=CSRReferenceSourceIndex.CSRReferenceSourceIndex.actual_csr_index view 2 Class Pattern.
 rewrite Valid in Index. exact(conj Pattern(conj Valid(conj Decode(conj Address Index)))).
Qed.
Lemma RC_14662 store:S.choice_14662 store<>Some S.RC.
Proof. discriminate. Qed.
Lemma RC_20545 store:S.choice_20545 store<>Some S.RC.
Proof. discriminate. Qed.
Lemma RC_20095 store:S.choice_20095 store<>Some S.RC.
Proof. unfold S.choice_20095. case:(is_zero(Store.acc 20546%num store));[exact(RC_14662 store)|exact(RC_20545 store)]. Qed.
Lemma RC_20037 store:S.choice_20037 store<>Some S.RC.
Proof. unfold S.choice_20037. case:(is_zero(Store.acc 20071%num store));[exact(RC_14662 store)|exact(RC_20095 store)]. Qed.
Lemma RC_19943 store:S.choice_19943 store<>Some S.RC.
Proof. unfold S.choice_19943. case:(is_zero(Store.acc 20013%num store));[exact(RC_14662 store)|exact(RC_20037 store)]. Qed.
Lemma RC_19039 store:S.choice_19039 store<>Some S.RC.
Proof. unfold S.choice_19039. case:(is_zero(Store.acc 19917%num store));[exact(RC_14662 store)|exact(RC_19943 store)]. Qed.
Lemma RC_19641 store:S.choice_19641 store<>Some S.RC.
Proof. discriminate. Qed.
Lemma RC_19218 store:S.choice_19218 store<>Some S.RC.
Proof. unfold S.choice_19218. case:(is_zero(Store.acc 19642%num store));[exact(RC_19039 store)|exact(RC_19641 store)]. Qed.
Lemma RC_19192 store:S.choice_19192 store<>Some S.RC.
Proof. unfold S.choice_19192. case:(is_zero(Store.acc 19194%num store));[exact(RC_19039 store)|exact(RC_19218 store)]. Qed.
Lemma RC_19134 store:S.choice_19134 store<>Some S.RC.
Proof. unfold S.choice_19134. case:(is_zero(Store.acc 19168%num store));[exact(RC_19039 store)|exact(RC_19192 store)]. Qed.
Lemma RC_19040 store:S.choice_19040 store<>Some S.RC.
Proof. unfold S.choice_19040. case:(is_zero(Store.acc 19110%num store));[exact(RC_19039 store)|exact(RC_19134 store)]. Qed.
Lemma RC_18113 store:S.choice_18113 store<>Some S.RC.
Proof. unfold S.choice_18113. case:(is_zero(Store.acc 18992%num store));[exact(RC_19039 store)|exact(RC_19040 store)]. Qed.
Lemma RC_18715 store:S.choice_18715 store=Some S.RC ->True.
Proof. by move=>_. Qed.
Lemma RC_18292 store:S.choice_18292 store=Some S.RC ->is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_18292. case Gate:(is_zero(Store.acc 18716%num store)).
 - move=>Bad;exfalso;exact(RC_18113 store Bad).
 - move=>Selected. reflexivity. Qed.
Lemma RC_18266 store:S.choice_18266 store=Some S.RC ->is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_18266. case:(is_zero(Store.acc 18268%num store));[move=>Bad;exfalso;exact(RC_18113 store Bad)|exact(RC_18292 store)]. Qed.
Lemma RC_18208 store:S.choice_18208 store=Some S.RC ->is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_18208. case:(is_zero(Store.acc 18242%num store));[move=>Bad;exfalso;exact(RC_18113 store Bad)|exact(RC_18266 store)]. Qed.
Lemma RC_18114 store:S.choice_18114 store=Some S.RC ->is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_18114. case:(is_zero(Store.acc 18184%num store));[move=>Bad;exfalso;exact(RC_18113 store Bad)|exact(RC_18208 store)]. Qed.
Lemma RC_17180 store:S.choice_17180 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_17180. case Gate:(is_zero(Store.acc 18066%num store)).
 - move=>Bad;exfalso;exact(RC_18113 store Bad).
 - move=>Selected. exact(conj Logic.eq_refl(RC_18114 store Selected)). Qed.
Lemma RC_17756 store:S.choice_17756 store<>Some S.RC.
Proof. discriminate. Qed.
Lemma RC_17333 store:S.choice_17333 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_17333. case:(is_zero(Store.acc 17757%num store));[exact(RC_17180 store)|move=>Bad;exfalso;exact(RC_17756 store Bad)]. Qed.
Lemma RC_17275 store:S.choice_17275 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_17275. case:(is_zero(Store.acc 17309%num store));[exact(RC_17180 store)|exact(RC_17333 store)]. Qed.
Lemma RC_17181 store:S.choice_17181 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_17181. case:(is_zero(Store.acc 17251%num store));[exact(RC_17180 store)|exact(RC_17275 store)]. Qed.
Lemma RC_16254 store:S.choice_16254 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_16254. case:(is_zero(Store.acc 17133%num store));[exact(RC_17180 store)|exact(RC_17181 store)]. Qed.
Lemma RC_16856 store:S.choice_16856 store<>Some S.RC.
Proof. discriminate. Qed.
Lemma RC_16433 store:S.choice_16433 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_16433. case:(is_zero(Store.acc 16857%num store));[exact(RC_16254 store)|move=>Bad;exfalso;exact(RC_16856 store Bad)]. Qed.
Lemma RC_16407 store:S.choice_16407 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_16407. case:(is_zero(Store.acc 16409%num store));[exact(RC_16254 store)|exact(RC_16433 store)]. Qed.
Lemma RC_16349 store:S.choice_16349 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_16349. case:(is_zero(Store.acc 16383%num store));[exact(RC_16254 store)|exact(RC_16407 store)]. Qed.
Lemma RC_16255 store:S.choice_16255 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_16255. case:(is_zero(Store.acc 16325%num store));[exact(RC_16254 store)|exact(RC_16349 store)]. Qed.
Lemma RC_15323 store:S.choice_15323 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_15323. case:(is_zero(Store.acc 16207%num store));[exact(RC_16254 store)|exact(RC_16255 store)]. Qed.
Lemma RC_15927 store:S.choice_15927 store<>Some S.RC.
Proof. discriminate. Qed.
Lemma RC_15503 store:S.choice_15503 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_15503. case:(is_zero(Store.acc 15928%num store));[exact(RC_15323 store)|move=>Bad;exfalso;exact(RC_15927 store Bad)]. Qed.
Lemma RC_15477 store:S.choice_15477 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_15477. case:(is_zero(Store.acc 15479%num store));[exact(RC_15323 store)|exact(RC_15503 store)]. Qed.
Lemma RC_15419 store:S.choice_15419 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_15419. case:(is_zero(Store.acc 15453%num store));[exact(RC_15323 store)|exact(RC_15477 store)]. Qed.
Lemma RC_15324 store:S.choice_15324 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_15324. case:(is_zero(Store.acc 15395%num store));[exact(RC_15323 store)|exact(RC_15419 store)]. Qed.
Lemma RC_14663 store:S.choice_14663 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_14663. case:(is_zero(Store.acc 15276%num store));[exact(RC_15323 store)|exact(RC_15324 store)]. Qed.
Lemma RC_14580 store:S.choice_14580 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_14580. case:(is_zero(Store.acc 9772%num store));[move=>Bad;exfalso;exact(RC_14662 store Bad)|exact(RC_14663 store)]. Qed.
Lemma RC_10205 store:S.choice_10205 store=Some S.RC ->is_zero(Store.acc 18066%num store)=false /\ is_zero(Store.acc 18716%num store)=false.
Proof. unfold S.choice_10205. exact(RC_14580 store). Qed.
Lemma guard_rc_pattern {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 18066%num(A.lane_store view))=false ->D.pattern 3(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have Match:=G.selected_pattern B.row_18066 view ltac:(unfold B.all_rows;do 13 right;left;reflexivity)Active.
 have Mask:D.mask=zext 32(G.mask32 B.row_18066)by vm_compute;reflexivity.
 have Literal:D.literal 3=zext 32(G.literal32 B.row_18066)by vm_compute;reflexivity.
 have LowMask:low 64 D.mask=D.mask by vm_compute;reflexivity.
 have Width:size(G.mask32 B.row_18066)=32 by vm_compute;reflexivity.
 unfold D.pattern. apply/eqP. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB LowMask Mask.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ Width)Match -Literal. reflexivity.
Qed.
Theorem selected_rc_fields {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 S.choice_10205(A.lane_store view)=Some S.RC ->
 D.pattern 3(Store.acc 14936%num(A.lane_store view)) /\
 is_zero(Store.acc 9772%num(A.lane_store view))=false /\
 Store.acc 14936%num(A.lane_store view)=Store.acc 9773%num(A.lane_store view) /\
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 /\
 Store.acc 21679%num(A.lane_store view)=extract 19 15(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Selected. have[Active AddressActive]:=RC_10205 _ Selected.
 have Pattern:=guard_rc_pattern view Active.
 have Class:List.In 3 D.operations by cbn[D.operations List.In];tauto.
 have[Valid[Unblocked Decode]]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction view 3 Class Pattern.
 have AddressField:=CSRReferenceAddressFields.CSRReferenceAddressFields.actual_address view 3 Class Pattern.
 have Width:size(Store.acc 15513%num(A.lane_store view)) = 12 by rewrite AddressField size_extract.
 have Typ:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view 15513%num ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity).
 have Node:=V.view_nodes view 18716%num _ ltac:(apply MisaRegisterAddressBindings.MisaRegisterAddressBindings.pending;unfold MisaRegisterAddressBindings.MisaRegisterAddressBindings.statements;do 2 right;left;reflexivity).
 have[_ Saved]:=P.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite(MisaSelectedImmediateControl.MisaSelectedImmediateControl.reference_literal_comparison 15513%num 12 [::true;false;false;false;false;false;false;false;true;true;false;false](from_nat 12 769)(A.lane_store view)(V.view_types view)Typ Width ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 change(Store.acc 18716%num(A.lane_store view)=[::Store.acc 15513%num(A.lane_store view)==from_nat 12 769])in Saved.
 have Address:Store.acc 15513%num(A.lane_store view)=from_nat 12 769.
 { case Equal:(Store.acc 15513%num(A.lane_store view)==from_nat 12 769)in Saved;first exact(eqP Equal).
   rewrite Saved in AddressActive. discriminate AddressActive. }
 have Index:=CSRReferenceSourceIndex.CSRReferenceSourceIndex.actual_csr_index view 3 Class Pattern.
 rewrite Valid in Index. exact(conj Pattern(conj Valid(conj Decode(conj Address Index)))).
Qed.
End MisaSelectedRegisterControl.
