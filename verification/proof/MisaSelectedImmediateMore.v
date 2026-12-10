From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MisaReferenceActualChoice ReferenceMULGuardExclusion CSRReferenceDestination CSRReferenceAddressFields CSRReferenceSourceIndex DecoderMaskProjection DUTBitwiseFunctionSelection UIntLiteralComparison MisaReferenceNextBindings ReferenceMscratchReadTypes ParameterizedRFTransitionCone MisaSelectedImmediateControl MisaImmediateAddressBindings.
Module MisaSelectedImmediateMore.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module G:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Lemma RSI_14662 store:S.choice_14662 store<>Some S.RSI.
Proof. discriminate. Qed.
Lemma RSI_20545 store:S.choice_20545 store<>Some S.RSI.
Proof. discriminate. Qed.
Lemma RSI_20095 store:S.choice_20095 store<>Some S.RSI.
Proof. unfold S.choice_20095. case:(is_zero(Store.acc 20546%num store));[exact(RSI_14662 store)|exact(RSI_20545 store)]. Qed.
Lemma RSI_20037 store:S.choice_20037 store<>Some S.RSI.
Proof. unfold S.choice_20037. case:(is_zero(Store.acc 20071%num store));[exact(RSI_14662 store)|exact(RSI_20095 store)]. Qed.
Lemma RSI_19943 store:S.choice_19943 store<>Some S.RSI.
Proof. unfold S.choice_19943. case:(is_zero(Store.acc 20013%num store));[exact(RSI_14662 store)|exact(RSI_20037 store)]. Qed.
Lemma RSI_19039 store:S.choice_19039 store<>Some S.RSI.
Proof. unfold S.choice_19039. case:(is_zero(Store.acc 19917%num store));[exact(RSI_14662 store)|exact(RSI_19943 store)]. Qed.
Lemma RSI_19641 store:S.choice_19641 store<>Some S.RSI.
Proof. discriminate. Qed.
Lemma RSI_19218 store:S.choice_19218 store<>Some S.RSI.
Proof. unfold S.choice_19218. case:(is_zero(Store.acc 19642%num store));[exact(RSI_19039 store)|exact(RSI_19641 store)]. Qed.
Lemma RSI_19192 store:S.choice_19192 store<>Some S.RSI.
Proof. unfold S.choice_19192. case:(is_zero(Store.acc 19194%num store));[exact(RSI_19039 store)|exact(RSI_19218 store)]. Qed.
Lemma RSI_19134 store:S.choice_19134 store<>Some S.RSI.
Proof. unfold S.choice_19134. case:(is_zero(Store.acc 19168%num store));[exact(RSI_19039 store)|exact(RSI_19192 store)]. Qed.
Lemma RSI_19040 store:S.choice_19040 store<>Some S.RSI.
Proof. unfold S.choice_19040. case:(is_zero(Store.acc 19110%num store));[exact(RSI_19039 store)|exact(RSI_19134 store)]. Qed.
Lemma RSI_18113 store:S.choice_18113 store<>Some S.RSI.
Proof. unfold S.choice_18113. case:(is_zero(Store.acc 18992%num store));[exact(RSI_19039 store)|exact(RSI_19040 store)]. Qed.
Lemma RSI_18715 store:S.choice_18715 store<>Some S.RSI.
Proof. discriminate. Qed.
Lemma RSI_18292 store:S.choice_18292 store<>Some S.RSI.
Proof. unfold S.choice_18292. case:(is_zero(Store.acc 18716%num store));[exact(RSI_18113 store)|exact(RSI_18715 store)]. Qed.
Lemma RSI_18266 store:S.choice_18266 store<>Some S.RSI.
Proof. unfold S.choice_18266. case:(is_zero(Store.acc 18268%num store));[exact(RSI_18113 store)|exact(RSI_18292 store)]. Qed.
Lemma RSI_18208 store:S.choice_18208 store<>Some S.RSI.
Proof. unfold S.choice_18208. case:(is_zero(Store.acc 18242%num store));[exact(RSI_18113 store)|exact(RSI_18266 store)]. Qed.
Lemma RSI_18114 store:S.choice_18114 store<>Some S.RSI.
Proof. unfold S.choice_18114. case:(is_zero(Store.acc 18184%num store));[exact(RSI_18113 store)|exact(RSI_18208 store)]. Qed.
Lemma RSI_17180 store:S.choice_17180 store<>Some S.RSI.
Proof. unfold S.choice_17180. case:(is_zero(Store.acc 18066%num store));[exact(RSI_18113 store)|exact(RSI_18114 store)]. Qed.
Lemma RSI_17756 store:S.choice_17756 store<>Some S.RSI.
Proof. discriminate. Qed.
Lemma RSI_17333 store:S.choice_17333 store<>Some S.RSI.
Proof. unfold S.choice_17333. case:(is_zero(Store.acc 17757%num store));[exact(RSI_17180 store)|exact(RSI_17756 store)]. Qed.
Lemma RSI_17275 store:S.choice_17275 store<>Some S.RSI.
Proof. unfold S.choice_17275. case:(is_zero(Store.acc 17309%num store));[exact(RSI_17180 store)|exact(RSI_17333 store)]. Qed.
Lemma RSI_17181 store:S.choice_17181 store<>Some S.RSI.
Proof. unfold S.choice_17181. case:(is_zero(Store.acc 17251%num store));[exact(RSI_17180 store)|exact(RSI_17275 store)]. Qed.
Lemma RSI_16254 store:S.choice_16254 store<>Some S.RSI.
Proof. unfold S.choice_16254. case:(is_zero(Store.acc 17133%num store));[exact(RSI_17180 store)|exact(RSI_17181 store)]. Qed.
Lemma RSI_16856 store:S.choice_16856 store=Some S.RSI ->True.
Proof. by move=>_. Qed.
Lemma RSI_16433 store:S.choice_16433 store=Some S.RSI ->is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_16433. case Gate:(is_zero(Store.acc 16857%num store)).
 - move=>Bad;exfalso;exact(RSI_16254 store Bad).
 - move=>Selected. reflexivity. Qed.
Lemma RSI_16407 store:S.choice_16407 store=Some S.RSI ->is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_16407. case:(is_zero(Store.acc 16409%num store));[move=>Bad;exfalso;exact(RSI_16254 store Bad)|exact(RSI_16433 store)]. Qed.
Lemma RSI_16349 store:S.choice_16349 store=Some S.RSI ->is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_16349. case:(is_zero(Store.acc 16383%num store));[move=>Bad;exfalso;exact(RSI_16254 store Bad)|exact(RSI_16407 store)]. Qed.
Lemma RSI_16255 store:S.choice_16255 store=Some S.RSI ->is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_16255. case:(is_zero(Store.acc 16325%num store));[move=>Bad;exfalso;exact(RSI_16254 store Bad)|exact(RSI_16349 store)]. Qed.
Lemma RSI_15323 store:S.choice_15323 store=Some S.RSI ->is_zero(Store.acc 16207%num store)=false /\ is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_15323. case Gate:(is_zero(Store.acc 16207%num store)).
 - move=>Bad;exfalso;exact(RSI_16254 store Bad).
 - move=>Selected. exact(conj Logic.eq_refl(RSI_16255 store Selected)). Qed.
Lemma RSI_15927 store:S.choice_15927 store<>Some S.RSI.
Proof. discriminate. Qed.
Lemma RSI_15503 store:S.choice_15503 store=Some S.RSI ->is_zero(Store.acc 16207%num store)=false /\ is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_15503. case:(is_zero(Store.acc 15928%num store));[exact(RSI_15323 store)|move=>Bad;exfalso;exact(RSI_15927 store Bad)]. Qed.
Lemma RSI_15477 store:S.choice_15477 store=Some S.RSI ->is_zero(Store.acc 16207%num store)=false /\ is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_15477. case:(is_zero(Store.acc 15479%num store));[exact(RSI_15323 store)|exact(RSI_15503 store)]. Qed.
Lemma RSI_15419 store:S.choice_15419 store=Some S.RSI ->is_zero(Store.acc 16207%num store)=false /\ is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_15419. case:(is_zero(Store.acc 15453%num store));[exact(RSI_15323 store)|exact(RSI_15477 store)]. Qed.
Lemma RSI_15324 store:S.choice_15324 store=Some S.RSI ->is_zero(Store.acc 16207%num store)=false /\ is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_15324. case:(is_zero(Store.acc 15395%num store));[exact(RSI_15323 store)|exact(RSI_15419 store)]. Qed.
Lemma RSI_14663 store:S.choice_14663 store=Some S.RSI ->is_zero(Store.acc 16207%num store)=false /\ is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_14663. case:(is_zero(Store.acc 15276%num store));[exact(RSI_15323 store)|exact(RSI_15324 store)]. Qed.
Lemma RSI_14580 store:S.choice_14580 store=Some S.RSI ->is_zero(Store.acc 16207%num store)=false /\ is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_14580. case:(is_zero(Store.acc 9772%num store));[move=>Bad;exfalso;exact(RSI_14662 store Bad)|exact(RSI_14663 store)]. Qed.
Lemma RSI_10205 store:S.choice_10205 store=Some S.RSI ->is_zero(Store.acc 16207%num store)=false /\ is_zero(Store.acc 16857%num store)=false.
Proof. unfold S.choice_10205. exact(RSI_14580 store). Qed.
Lemma guard_rsi_pattern {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 16207%num(A.lane_store view))=false ->D.pattern 6(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have Match:=G.selected_pattern B.row_16207 view ltac:(unfold B.all_rows;do 11 right;left;reflexivity)Active.
 have Mask:D.mask=zext 32(G.mask32 B.row_16207)by vm_compute;reflexivity.
 have Literal:D.literal 6=zext 32(G.literal32 B.row_16207)by vm_compute;reflexivity.
 have LowMask:low 64 D.mask=D.mask by vm_compute;reflexivity.
 have Width:size(G.mask32 B.row_16207)=32 by vm_compute;reflexivity.
 unfold D.pattern. apply/eqP. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB LowMask Mask.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ Width)Match -Literal. reflexivity.
Qed.
Theorem selected_rsi_fields {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 S.choice_10205(A.lane_store view)=Some S.RSI ->
 D.pattern 6(Store.acc 14936%num(A.lane_store view)) /\
 is_zero(Store.acc 9772%num(A.lane_store view))=false /\
 Store.acc 14936%num(A.lane_store view)=Store.acc 9773%num(A.lane_store view) /\
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 /\
 Store.acc 21679%num(A.lane_store view)=extract 19 15(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Selected. have[Active AddressActive]:=RSI_10205 _ Selected.
 have Pattern:=guard_rsi_pattern view Active.
 have Class:List.In 6 D.operations by cbn[D.operations List.In];tauto.
 have[Valid[Unblocked Decode]]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction view 6 Class Pattern.
 have AddressField:=CSRReferenceAddressFields.CSRReferenceAddressFields.actual_address view 6 Class Pattern.
 have Width:size(Store.acc 15513%num(A.lane_store view)) = 12 by rewrite AddressField size_extract.
 have Typ:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view 15513%num ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity).
 have Node:=V.view_nodes view 16857%num _ ltac:(apply MisaImmediateAddressBindings.MisaImmediateAddressBindings.pending;unfold MisaImmediateAddressBindings.MisaImmediateAddressBindings.statements;do 0 right;left;reflexivity).
 have[_ Saved]:=P.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite(MisaSelectedImmediateControl.MisaSelectedImmediateControl.reference_literal_comparison 15513%num 12 [::true;false;false;false;false;false;false;false;true;true;false;false](from_nat 12 769)(A.lane_store view)(V.view_types view)Typ Width ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 change(Store.acc 16857%num(A.lane_store view)=[::Store.acc 15513%num(A.lane_store view)==from_nat 12 769])in Saved.
 have Address:Store.acc 15513%num(A.lane_store view)=from_nat 12 769.
 { case Equal:(Store.acc 15513%num(A.lane_store view)==from_nat 12 769)in Saved;first exact(eqP Equal).
   rewrite Saved in AddressActive. discriminate AddressActive. }
 have Index:=CSRReferenceSourceIndex.CSRReferenceSourceIndex.actual_csr_index view 6 Class Pattern.
 rewrite Valid in Index. exact(conj Pattern(conj Valid(conj Decode(conj Address Index)))).
Qed.
Lemma RCI_14662 store:S.choice_14662 store<>Some S.RCI.
Proof. discriminate. Qed.
Lemma RCI_20545 store:S.choice_20545 store<>Some S.RCI.
Proof. discriminate. Qed.
Lemma RCI_20095 store:S.choice_20095 store<>Some S.RCI.
Proof. unfold S.choice_20095. case:(is_zero(Store.acc 20546%num store));[exact(RCI_14662 store)|exact(RCI_20545 store)]. Qed.
Lemma RCI_20037 store:S.choice_20037 store<>Some S.RCI.
Proof. unfold S.choice_20037. case:(is_zero(Store.acc 20071%num store));[exact(RCI_14662 store)|exact(RCI_20095 store)]. Qed.
Lemma RCI_19943 store:S.choice_19943 store<>Some S.RCI.
Proof. unfold S.choice_19943. case:(is_zero(Store.acc 20013%num store));[exact(RCI_14662 store)|exact(RCI_20037 store)]. Qed.
Lemma RCI_19039 store:S.choice_19039 store<>Some S.RCI.
Proof. unfold S.choice_19039. case:(is_zero(Store.acc 19917%num store));[exact(RCI_14662 store)|exact(RCI_19943 store)]. Qed.
Lemma RCI_19641 store:S.choice_19641 store<>Some S.RCI.
Proof. discriminate. Qed.
Lemma RCI_19218 store:S.choice_19218 store<>Some S.RCI.
Proof. unfold S.choice_19218. case:(is_zero(Store.acc 19642%num store));[exact(RCI_19039 store)|exact(RCI_19641 store)]. Qed.
Lemma RCI_19192 store:S.choice_19192 store<>Some S.RCI.
Proof. unfold S.choice_19192. case:(is_zero(Store.acc 19194%num store));[exact(RCI_19039 store)|exact(RCI_19218 store)]. Qed.
Lemma RCI_19134 store:S.choice_19134 store<>Some S.RCI.
Proof. unfold S.choice_19134. case:(is_zero(Store.acc 19168%num store));[exact(RCI_19039 store)|exact(RCI_19192 store)]. Qed.
Lemma RCI_19040 store:S.choice_19040 store<>Some S.RCI.
Proof. unfold S.choice_19040. case:(is_zero(Store.acc 19110%num store));[exact(RCI_19039 store)|exact(RCI_19134 store)]. Qed.
Lemma RCI_18113 store:S.choice_18113 store<>Some S.RCI.
Proof. unfold S.choice_18113. case:(is_zero(Store.acc 18992%num store));[exact(RCI_19039 store)|exact(RCI_19040 store)]. Qed.
Lemma RCI_18715 store:S.choice_18715 store<>Some S.RCI.
Proof. discriminate. Qed.
Lemma RCI_18292 store:S.choice_18292 store<>Some S.RCI.
Proof. unfold S.choice_18292. case:(is_zero(Store.acc 18716%num store));[exact(RCI_18113 store)|exact(RCI_18715 store)]. Qed.
Lemma RCI_18266 store:S.choice_18266 store<>Some S.RCI.
Proof. unfold S.choice_18266. case:(is_zero(Store.acc 18268%num store));[exact(RCI_18113 store)|exact(RCI_18292 store)]. Qed.
Lemma RCI_18208 store:S.choice_18208 store<>Some S.RCI.
Proof. unfold S.choice_18208. case:(is_zero(Store.acc 18242%num store));[exact(RCI_18113 store)|exact(RCI_18266 store)]. Qed.
Lemma RCI_18114 store:S.choice_18114 store<>Some S.RCI.
Proof. unfold S.choice_18114. case:(is_zero(Store.acc 18184%num store));[exact(RCI_18113 store)|exact(RCI_18208 store)]. Qed.
Lemma RCI_17180 store:S.choice_17180 store<>Some S.RCI.
Proof. unfold S.choice_17180. case:(is_zero(Store.acc 18066%num store));[exact(RCI_18113 store)|exact(RCI_18114 store)]. Qed.
Lemma RCI_17756 store:S.choice_17756 store<>Some S.RCI.
Proof. discriminate. Qed.
Lemma RCI_17333 store:S.choice_17333 store<>Some S.RCI.
Proof. unfold S.choice_17333. case:(is_zero(Store.acc 17757%num store));[exact(RCI_17180 store)|exact(RCI_17756 store)]. Qed.
Lemma RCI_17275 store:S.choice_17275 store<>Some S.RCI.
Proof. unfold S.choice_17275. case:(is_zero(Store.acc 17309%num store));[exact(RCI_17180 store)|exact(RCI_17333 store)]. Qed.
Lemma RCI_17181 store:S.choice_17181 store<>Some S.RCI.
Proof. unfold S.choice_17181. case:(is_zero(Store.acc 17251%num store));[exact(RCI_17180 store)|exact(RCI_17275 store)]. Qed.
Lemma RCI_16254 store:S.choice_16254 store<>Some S.RCI.
Proof. unfold S.choice_16254. case:(is_zero(Store.acc 17133%num store));[exact(RCI_17180 store)|exact(RCI_17181 store)]. Qed.
Lemma RCI_16856 store:S.choice_16856 store<>Some S.RCI.
Proof. discriminate. Qed.
Lemma RCI_16433 store:S.choice_16433 store<>Some S.RCI.
Proof. unfold S.choice_16433. case:(is_zero(Store.acc 16857%num store));[exact(RCI_16254 store)|exact(RCI_16856 store)]. Qed.
Lemma RCI_16407 store:S.choice_16407 store<>Some S.RCI.
Proof. unfold S.choice_16407. case:(is_zero(Store.acc 16409%num store));[exact(RCI_16254 store)|exact(RCI_16433 store)]. Qed.
Lemma RCI_16349 store:S.choice_16349 store<>Some S.RCI.
Proof. unfold S.choice_16349. case:(is_zero(Store.acc 16383%num store));[exact(RCI_16254 store)|exact(RCI_16407 store)]. Qed.
Lemma RCI_16255 store:S.choice_16255 store<>Some S.RCI.
Proof. unfold S.choice_16255. case:(is_zero(Store.acc 16325%num store));[exact(RCI_16254 store)|exact(RCI_16349 store)]. Qed.
Lemma RCI_15323 store:S.choice_15323 store<>Some S.RCI.
Proof. unfold S.choice_15323. case:(is_zero(Store.acc 16207%num store));[exact(RCI_16254 store)|exact(RCI_16255 store)]. Qed.
Lemma RCI_15927 store:S.choice_15927 store=Some S.RCI ->True.
Proof. by move=>_. Qed.
Lemma RCI_15503 store:S.choice_15503 store=Some S.RCI ->is_zero(Store.acc 15928%num store)=false.
Proof. unfold S.choice_15503. case Gate:(is_zero(Store.acc 15928%num store)).
 - move=>Bad;exfalso;exact(RCI_15323 store Bad).
 - move=>Selected. reflexivity. Qed.
Lemma RCI_15477 store:S.choice_15477 store=Some S.RCI ->is_zero(Store.acc 15928%num store)=false.
Proof. unfold S.choice_15477. case:(is_zero(Store.acc 15479%num store));[move=>Bad;exfalso;exact(RCI_15323 store Bad)|exact(RCI_15503 store)]. Qed.
Lemma RCI_15419 store:S.choice_15419 store=Some S.RCI ->is_zero(Store.acc 15928%num store)=false.
Proof. unfold S.choice_15419. case:(is_zero(Store.acc 15453%num store));[move=>Bad;exfalso;exact(RCI_15323 store Bad)|exact(RCI_15477 store)]. Qed.
Lemma RCI_15324 store:S.choice_15324 store=Some S.RCI ->is_zero(Store.acc 15928%num store)=false.
Proof. unfold S.choice_15324. case:(is_zero(Store.acc 15395%num store));[move=>Bad;exfalso;exact(RCI_15323 store Bad)|exact(RCI_15419 store)]. Qed.
Lemma RCI_14663 store:S.choice_14663 store=Some S.RCI ->is_zero(Store.acc 15276%num store)=false /\ is_zero(Store.acc 15928%num store)=false.
Proof. unfold S.choice_14663. case Gate:(is_zero(Store.acc 15276%num store)).
 - move=>Bad;exfalso;exact(RCI_15323 store Bad).
 - move=>Selected. exact(conj Logic.eq_refl(RCI_15324 store Selected)). Qed.
Lemma RCI_14580 store:S.choice_14580 store=Some S.RCI ->is_zero(Store.acc 15276%num store)=false /\ is_zero(Store.acc 15928%num store)=false.
Proof. unfold S.choice_14580. case:(is_zero(Store.acc 9772%num store));[move=>Bad;exfalso;exact(RCI_14662 store Bad)|exact(RCI_14663 store)]. Qed.
Lemma RCI_10205 store:S.choice_10205 store=Some S.RCI ->is_zero(Store.acc 15276%num store)=false /\ is_zero(Store.acc 15928%num store)=false.
Proof. unfold S.choice_10205. exact(RCI_14580 store). Qed.
Lemma guard_rci_pattern {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 15276%num(A.lane_store view))=false ->D.pattern 7(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have Match:=G.selected_pattern B.row_15276 view ltac:(unfold B.all_rows;do 10 right;left;reflexivity)Active.
 have Mask:D.mask=zext 32(G.mask32 B.row_15276)by vm_compute;reflexivity.
 have Literal:D.literal 7=zext 32(G.literal32 B.row_15276)by vm_compute;reflexivity.
 have LowMask:low 64 D.mask=D.mask by vm_compute;reflexivity.
 have Width:size(G.mask32 B.row_15276)=32 by vm_compute;reflexivity.
 unfold D.pattern. apply/eqP. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB LowMask Mask.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ Width)Match -Literal. reflexivity.
Qed.
Theorem selected_rci_fields {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 S.choice_10205(A.lane_store view)=Some S.RCI ->
 D.pattern 7(Store.acc 14936%num(A.lane_store view)) /\
 is_zero(Store.acc 9772%num(A.lane_store view))=false /\
 Store.acc 14936%num(A.lane_store view)=Store.acc 9773%num(A.lane_store view) /\
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 /\
 Store.acc 21679%num(A.lane_store view)=extract 19 15(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Selected. have[Active AddressActive]:=RCI_10205 _ Selected.
 have Pattern:=guard_rci_pattern view Active.
 have Class:List.In 7 D.operations by cbn[D.operations List.In];tauto.
 have[Valid[Unblocked Decode]]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction view 7 Class Pattern.
 have AddressField:=CSRReferenceAddressFields.CSRReferenceAddressFields.actual_address view 7 Class Pattern.
 have Width:size(Store.acc 15513%num(A.lane_store view)) = 12 by rewrite AddressField size_extract.
 have Typ:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view 15513%num ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity).
 have Node:=V.view_nodes view 15928%num _ ltac:(apply MisaImmediateAddressBindings.MisaImmediateAddressBindings.pending;unfold MisaImmediateAddressBindings.MisaImmediateAddressBindings.statements;do 1 right;left;reflexivity).
 have[_ Saved]:=P.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite(MisaSelectedImmediateControl.MisaSelectedImmediateControl.reference_literal_comparison 15513%num 12 [::true;false;false;false;false;false;false;false;true;true;false;false](from_nat 12 769)(A.lane_store view)(V.view_types view)Typ Width ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 change(Store.acc 15928%num(A.lane_store view)=[::Store.acc 15513%num(A.lane_store view)==from_nat 12 769])in Saved.
 have Address:Store.acc 15513%num(A.lane_store view)=from_nat 12 769.
 { case Equal:(Store.acc 15513%num(A.lane_store view)==from_nat 12 769)in Saved;first exact(eqP Equal).
   rewrite Saved in AddressActive. discriminate AddressActive. }
 have Index:=CSRReferenceSourceIndex.CSRReferenceSourceIndex.actual_csr_index view 7 Class Pattern.
 rewrite Valid in Index. exact(conj Pattern(conj Valid(conj Decode(conj Address Index)))).
Qed.
End MisaSelectedImmediateMore.
