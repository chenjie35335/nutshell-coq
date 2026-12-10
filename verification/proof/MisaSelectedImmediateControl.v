From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MisaReferenceActualChoice ReferenceMULGuardExclusion CSRReferenceDestination CSRReferenceAddressFields CSRReferenceSourceIndex DecoderMaskProjection DUTBitwiseFunctionSelection UIntLiteralComparison MisaReferenceNextBindings ReferenceMscratchReadTypes ParameterizedRFTransitionCone.
Module MisaSelectedImmediateControl.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module G:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Lemma reference_literal_comparison source width literal encoding store te :
 TE.vtyp source te = Fuint width -> size (Store.acc source store) = width ->
 size literal = width -> literal = encoding ->
 C.value (@Eprim_binop VarOrder.T (Bcomp Beq)
 (@Eref VarOrder.T source) (@Econst VarOrder.T (Fuint width) literal)) store te =
 [::Store.acc source store == encoding].
Proof.
 move=> SourceType SourceWidth LiteralWidth Encoding.
 rewrite LoExpressionFacts.value_binary. cbn [LoFirrtl.type_of_fexpr].
 rewrite SourceType UIntLiteralComparison.UIntLiteralComparison.value_ref UIntLiteralComparison.UIntLiteralComparison.value_literal LiteralWidth subnn zext0.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite SourceWidth LiteralWidth maxnn subnn !zext0 Encoding. reflexivity.
Qed.
Lemma choice_not_rwi test left right:left<>Some S.RWI ->right<>Some S.RWI ->(if test then right else left)<>Some S.RWI.
Proof. by case:test. Qed.
Lemma choice_property test left right (R:Prop):(left=Some S.RWI ->R) ->(right=Some S.RWI ->R) ->(if test then right else left)=Some S.RWI ->R.
Proof. by case:test. Qed.
Lemma excludes_14662 store:S.choice_14662 store<>Some S.RWI.
Proof. discriminate. Qed.
Lemma excludes_20545 store:S.choice_20545 store<>Some S.RWI.
Proof. discriminate. Qed.
Lemma excludes_19641 store:S.choice_19641 store<>Some S.RWI.
Proof. discriminate. Qed.
Lemma excludes_18715 store:S.choice_18715 store<>Some S.RWI.
Proof. discriminate. Qed.
Lemma excludes_16856 store:S.choice_16856 store<>Some S.RWI.
Proof. discriminate. Qed.
Lemma excludes_15927 store:S.choice_15927 store<>Some S.RWI.
Proof. discriminate. Qed.
Lemma excludes_20095 store:S.choice_20095 store<>Some S.RWI.
Proof. unfold S.choice_20095. apply choice_not_rwi;[exact(excludes_20545 store)|exact(excludes_14662 store)]. Qed.
Lemma excludes_20037 store:S.choice_20037 store<>Some S.RWI.
Proof. unfold S.choice_20037. apply choice_not_rwi;[exact(excludes_20095 store)|exact(excludes_14662 store)]. Qed.
Lemma excludes_19943 store:S.choice_19943 store<>Some S.RWI.
Proof. unfold S.choice_19943. apply choice_not_rwi;[exact(excludes_20037 store)|exact(excludes_14662 store)]. Qed.
Lemma excludes_19039 store:S.choice_19039 store<>Some S.RWI.
Proof. unfold S.choice_19039. apply choice_not_rwi;[exact(excludes_19943 store)|exact(excludes_14662 store)]. Qed.
Lemma excludes_19218 store:S.choice_19218 store<>Some S.RWI.
Proof. unfold S.choice_19218. apply choice_not_rwi;[exact(excludes_19641 store)|exact(excludes_19039 store)]. Qed.
Lemma excludes_19192 store:S.choice_19192 store<>Some S.RWI.
Proof. unfold S.choice_19192. apply choice_not_rwi;[exact(excludes_19218 store)|exact(excludes_19039 store)]. Qed.
Lemma excludes_19134 store:S.choice_19134 store<>Some S.RWI.
Proof. unfold S.choice_19134. apply choice_not_rwi;[exact(excludes_19192 store)|exact(excludes_19039 store)]. Qed.
Lemma excludes_19040 store:S.choice_19040 store<>Some S.RWI.
Proof. unfold S.choice_19040. apply choice_not_rwi;[exact(excludes_19134 store)|exact(excludes_19039 store)]. Qed.
Lemma excludes_18113 store:S.choice_18113 store<>Some S.RWI.
Proof. unfold S.choice_18113. apply choice_not_rwi;[exact(excludes_19040 store)|exact(excludes_19039 store)]. Qed.
Lemma excludes_18292 store:S.choice_18292 store<>Some S.RWI.
Proof. unfold S.choice_18292. apply choice_not_rwi;[exact(excludes_18715 store)|exact(excludes_18113 store)]. Qed.
Lemma excludes_18266 store:S.choice_18266 store<>Some S.RWI.
Proof. unfold S.choice_18266. apply choice_not_rwi;[exact(excludes_18292 store)|exact(excludes_18113 store)]. Qed.
Lemma excludes_18208 store:S.choice_18208 store<>Some S.RWI.
Proof. unfold S.choice_18208. apply choice_not_rwi;[exact(excludes_18266 store)|exact(excludes_18113 store)]. Qed.
Lemma excludes_18114 store:S.choice_18114 store<>Some S.RWI.
Proof. unfold S.choice_18114. apply choice_not_rwi;[exact(excludes_18208 store)|exact(excludes_18113 store)]. Qed.
Lemma excludes_17180 store:S.choice_17180 store<>Some S.RWI.
Proof. unfold S.choice_17180. apply choice_not_rwi;[exact(excludes_18114 store)|exact(excludes_18113 store)]. Qed.
Lemma selected_17333 store:S.choice_17333 store=Some S.RWI ->is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_17333. case Guard:(is_zero(Store.acc 17757%num store));last by move=>_;reflexivity. move=>Bad;exfalso;exact(excludes_17180 store Bad). Qed.
Lemma selected_17275 store:S.choice_17275 store=Some S.RWI ->is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_17275. apply choice_property;[exact(selected_17333 store)|move=>Bad;exfalso;exact(excludes_17180 store Bad)]. Qed.
Lemma selected_17181 store:S.choice_17181 store=Some S.RWI ->is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_17181. apply choice_property;[exact(selected_17275 store)|move=>Bad;exfalso;exact(excludes_17180 store Bad)]. Qed.
Lemma selected_16254 store:S.choice_16254 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_16254. case Guard:(is_zero(Store.acc 17133%num store)).
 - move=>Bad;exfalso;exact(excludes_17180 store Bad).
 - move=>Selected. exact(conj Logic.eq_refl(selected_17181 store Selected)).
Qed.
Lemma selected_16433 store:S.choice_16433 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_16433. apply choice_property;[move=>Bad;exfalso;exact(excludes_16856 store Bad)|exact(selected_16254 store)]. Qed.
Lemma selected_16407 store:S.choice_16407 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_16407. apply choice_property;[exact(selected_16433 store)|exact(selected_16254 store)]. Qed.
Lemma selected_16349 store:S.choice_16349 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_16349. apply choice_property;[exact(selected_16407 store)|exact(selected_16254 store)]. Qed.
Lemma selected_16255 store:S.choice_16255 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_16255. apply choice_property;[exact(selected_16349 store)|exact(selected_16254 store)]. Qed.
Lemma selected_15323 store:S.choice_15323 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_15323. apply choice_property;[exact(selected_16255 store)|exact(selected_16254 store)]. Qed.
Lemma selected_15503 store:S.choice_15503 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_15503. apply choice_property;[move=>Bad;exfalso;exact(excludes_15927 store Bad)|exact(selected_15323 store)]. Qed.
Lemma selected_15477 store:S.choice_15477 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_15477. apply choice_property;[exact(selected_15503 store)|exact(selected_15323 store)]. Qed.
Lemma selected_15419 store:S.choice_15419 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_15419. apply choice_property;[exact(selected_15477 store)|exact(selected_15323 store)]. Qed.
Lemma selected_15324 store:S.choice_15324 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_15324. apply choice_property;[exact(selected_15419 store)|exact(selected_15323 store)]. Qed.
Lemma selected_14663 store:S.choice_14663 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_14663. apply choice_property;[exact(selected_15324 store)|exact(selected_15323 store)]. Qed.
Lemma selected_14580 store:S.choice_14580 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_14580. apply choice_property;[exact(selected_14663 store)|move=>Bad;exfalso;exact(excludes_14662 store Bad)]. Qed.
Lemma selected_10205 store:S.choice_10205 store=Some S.RWI ->is_zero(Store.acc 17133%num store)=false /\is_zero(Store.acc 17757%num store)=false.
Proof. unfold S.choice_10205. exact(selected_14580 store). Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma guard_csrrwi_pattern {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 17133%num(A.lane_store view))=false ->D.pattern 5(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active.
 have Match:=G.selected_pattern B.row_17133 view ltac:(unfold B.all_rows;do 12 right;left;reflexivity)Active.
 have Mask:D.mask=zext 32(G.mask32 B.row_17133)by vm_compute;reflexivity.
 have Literal:D.literal 5=zext 32(G.literal32 B.row_17133)by vm_compute;reflexivity.
 have LowMask:low 64 D.mask=D.mask by vm_compute;reflexivity.
 have Width:size(G.mask32 B.row_17133)=32 by vm_compute;reflexivity.
 unfold D.pattern. apply/eqP. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB LowMask Mask.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ Width)Match -Literal. reflexivity.
Qed.
Theorem selected_csrrwi_fields {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 S.choice_10205(A.lane_store view)=Some S.RWI ->
 D.pattern 5(Store.acc 14936%num(A.lane_store view)) /\
 is_zero(Store.acc 9772%num(A.lane_store view))=false /\
 Store.acc 14936%num(A.lane_store view)=Store.acc 9773%num(A.lane_store view) /\
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 /\
 Store.acc 21679%num(A.lane_store view)=extract 19 15(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Selected. have[Active AddressActive]:=selected_10205 _ Selected.
 have Pattern:=guard_csrrwi_pattern view Active.
 have Class:List.In 5 D.operations by cbn[D.operations List.In];tauto.
 have[Valid[Unblocked Decode]]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction view 5 Class Pattern.
 have AddressField:=CSRReferenceAddressFields.CSRReferenceAddressFields.actual_address view 5 Class Pattern.
 have Width:size(Store.acc 15513%num(A.lane_store view)) = 12 by rewrite AddressField size_extract.
 have Typ:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view 15513%num ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity).
 have Node:=V.view_nodes view 17757%num _ ltac:(apply MisaReferenceNextBindings.MisaReferenceNextBindings.pending;unfold MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 39 right;left;reflexivity).
 have[_ Saved]:=P.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite(reference_literal_comparison 15513%num 12 [::true;false;false;false;false;false;false;false;true;true;false;false](from_nat 12 769)(A.lane_store view)(V.view_types view)Typ Width ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 change(Store.acc 17757%num(A.lane_store view)=[::Store.acc 15513%num(A.lane_store view)==from_nat 12 769])in Saved.
 have Address:Store.acc 15513%num(A.lane_store view)=from_nat 12 769.
 { case Equal:(Store.acc 15513%num(A.lane_store view)==from_nat 12 769)in Saved;first exact(eqP Equal).
   rewrite Saved in AddressActive. discriminate AddressActive. }
 have Index:=CSRReferenceSourceIndex.CSRReferenceSourceIndex.actual_csr_index view 5 Class Pattern.
 rewrite Valid in Index. exact(conj Pattern(conj Valid(conj Decode(conj Address Index)))).
Qed.
Print Assumptions selected_csrrwi_fields.
End MisaSelectedImmediateControl.
