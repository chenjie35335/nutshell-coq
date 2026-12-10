From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTCAndiDestination DUTBitwiseImmediateI DUTRVCImmediateBitPatterns DUTRawDecodedImmediate DUTImmediatePayloadFormats.
Module DUTCAndiImmediate.
Lemma first_immediate prefix row suffix store :
 List.Forall(fun item:VarOrder.T*nat=>is_zero(Store.acc item.1 store)=true)prefix ->
 is_zero(Store.acc row.1 store)=false ->
 DUTRVCImmediatePriority.DUTRVCImmediatePriority.priority(prefix++row::suffix)store=row.2.
Proof.
 elim:prefix=>[|head tail IH].
 - intros _ Active. by rewrite /DUTRVCImmediatePriority.DUTRVCImmediatePriority.priority /= Active.
 - intros Prefix Active. inversion Prefix as[|head' tail' Head Rest];subst.
   change((if is_zero(Store.acc head.1 store)then DUTRVCImmediatePriority.DUTRVCImmediatePriority.priority(tail++row::suffix)store else head.2)=row.2).
   rewrite Head. exact(IH Rest Active).
Qed.
Lemma split_rows : DUTRVCImmediatePriority.DUTRVCImmediatePriority.rows0=
 take 13 DUTRVCImmediatePriority.DUTRVCImmediatePriority.rows0++(DUTRVCDestinationTag.DUTRVCDestinationTag.condition 13,10)::drop 14 DUTRVCImmediatePriority.DUTRVCImmediatePriority.rows0.
Proof. reflexivity. Qed.
Theorem selected_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTCAndiControl.DUTCAndiControl.selected tt)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 10.
Proof.
 intro Pattern. have Guard:=DUTCAndiDestination.DUTCAndiDestination.source_pattern_guard view tt(erefl true)Pattern.
 have Conditions:forall i,i<13 ->is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition i)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { intros i Earlier. have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false 13 i _ (erefl true)Earlier Guard.
 rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view i(ltn_trans Earlier(erefl true:13<33)))(negbTE No). reflexivity. }
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 13 DUTRVCImmediatePriority.DUTRVCImmediatePriority.rows0).
 {
 apply List.Forall_cons;[exact(Conditions 0(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 1(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 2(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 3(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 4(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 5(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 6(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 7(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 8(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 9(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 10(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 11(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 12(erefl true))|].
 constructor. }
 have Active:is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition 13)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { move/andP:Guard=>[Match _]. rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view 13(erefl true))Match. reflexivity. }
 rewrite -(DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_priority view false) -DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.rows_0 split_rows.
 exact(first_immediate _ (DUTRVCDestinationTag.DUTRVCDestinationTag.condition 13,10) _ _ Prefix Active).
Qed.
Local Opaque LoCircuit.LoCircuit.fit.
Lemma selected_lookup store :
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num store) = 10 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false store=true ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded false store=
 DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
Proof.
 intros Tag Compressed.
 unfold DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded,DUTImmediateLookup.DUTImmediateLookup.value_49900. rewrite Compressed.
 unfold DUTImmediateLookup.DUTImmediateLookup.value_50010,
 DUTImmediateLookup.DUTImmediateLookup.value_50013,
 DUTImmediateLookup.DUTImmediateLookup.value_50014,
 DUTImmediateLookup.DUTImmediateLookup.value_50046,
 DUTImmediateLookup.DUTImmediateLookup.guard_50046,
 DUTImmediateLookup.DUTImmediateLookup.value_50015,
 DUTImmediateLookup.DUTImmediateLookup.value_50016,
 DUTImmediateLookup.DUTImmediateLookup.value_50048,
 DUTImmediateLookup.DUTImmediateLookup.guard_50048,
 DUTImmediateLookup.DUTImmediateLookup.value_50017,
 DUTImmediateLookup.DUTImmediateLookup.value_50018,
 DUTImmediateLookup.DUTImmediateLookup.value_50050,
 DUTImmediateLookup.DUTImmediateLookup.guard_50050,
 DUTImmediateLookup.DUTImmediateLookup.value_50019,
 DUTImmediateLookup.DUTImmediateLookup.value_50020,
 DUTImmediateLookup.DUTImmediateLookup.value_50052,
 DUTImmediateLookup.DUTImmediateLookup.guard_50052,
 DUTImmediateLookup.DUTImmediateLookup.value_50021,
 DUTImmediateLookup.DUTImmediateLookup.value_50022,
 DUTImmediateLookup.DUTImmediateLookup.value_50054,
 DUTImmediateLookup.DUTImmediateLookup.guard_50054,
 DUTImmediateLookup.DUTImmediateLookup.value_50023,
 DUTImmediateLookup.DUTImmediateLookup.value_50024,
 DUTImmediateLookup.DUTImmediateLookup.value_50056,
 DUTImmediateLookup.DUTImmediateLookup.guard_50056,
 DUTImmediateLookup.DUTImmediateLookup.value_50025,
 DUTImmediateLookup.DUTImmediateLookup.value_50026,
 DUTImmediateLookup.DUTImmediateLookup.value_50058,
 DUTImmediateLookup.DUTImmediateLookup.guard_50058,
 DUTImmediateLookup.DUTImmediateLookup.value_50027,
 DUTImmediateLookup.DUTImmediateLookup.value_50028,
 DUTImmediateLookup.DUTImmediateLookup.value_50060,
 DUTImmediateLookup.DUTImmediateLookup.guard_50060,
 DUTImmediateLookup.DUTImmediateLookup.value_50029,
 DUTImmediateLookup.DUTImmediateLookup.value_50030,
 DUTImmediateLookup.DUTImmediateLookup.value_50062,
 DUTImmediateLookup.DUTImmediateLookup.guard_50062,
 DUTImmediateLookup.DUTImmediateLookup.value_50031,
 DUTImmediateLookup.DUTImmediateLookup.value_50032,
 DUTImmediateLookup.DUTImmediateLookup.value_50064,
 DUTImmediateLookup.DUTImmediateLookup.guard_50064,
 DUTImmediateLookup.DUTImmediateLookup.value_50033,
 DUTImmediateLookup.DUTImmediateLookup.value_50034,
 DUTImmediateLookup.DUTImmediateLookup.value_50066,
 DUTImmediateLookup.DUTImmediateLookup.guard_50066,
 DUTImmediateLookup.DUTImmediateLookup.value_50035,
 DUTImmediateLookup.DUTImmediateLookup.value_50036,
 DUTImmediateLookup.DUTImmediateLookup.value_50068,
 DUTImmediateLookup.DUTImmediateLookup.guard_50068,
 DUTImmediateLookup.DUTImmediateLookup.value_50037,
 DUTImmediateLookup.DUTImmediateLookup.value_50038,
 DUTImmediateLookup.DUTImmediateLookup.value_50070,
 DUTImmediateLookup.DUTImmediateLookup.guard_50070,
 DUTImmediateLookup.DUTImmediateLookup.value_50039,
 DUTImmediateLookup.DUTImmediateLookup.value_50040,
 DUTImmediateLookup.DUTImmediateLookup.value_50072,
 DUTImmediateLookup.DUTImmediateLookup.guard_50072,
 DUTImmediateLookup.DUTImmediateLookup.value_50041,
 DUTImmediateLookup.DUTImmediateLookup.value_50042,
 DUTImmediateLookup.DUTImmediateLookup.value_50074,
 DUTImmediateLookup.DUTImmediateLookup.guard_50074,
 DUTImmediateLookup.DUTImmediateLookup.value_50043,
 DUTImmediateLookup.DUTImmediateLookup.value_50044,
 DUTImmediateLookup.DUTImmediateLookup.value_50076,
 DUTImmediateLookup.DUTImmediateLookup.guard_50076,
 DUTImmediateLookup.DUTImmediateLookup.value_50045,
 DUTImmediateLookup.DUTImmediateLookup.value_50077,
 DUTImmediateLookup.DUTImmediateLookup.guard_50077.
 rewrite Tag.
 set word:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50055(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
 change(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(low 64 word)))(zeros 64)))(zeros 64)))(zeros 64)))(zeros 64)))(zeros 64)))))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store)).
 rewrite(OperandForwardMux.operand_or_zero_left 64 _ (size_low 64 word)).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 repeat first [rewrite (OperandForwardMux.operand_or_zero_right 64 _ (size_low 64 word)) | rewrite (low_low _ (leqnn 64))].
 have Keep:=low_size word. rewrite(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50055 _)in Keep.
 rewrite Keep /word DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li_value. reflexivity.
Qed.
Theorem actual_immediate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTCAndiControl.DUTCAndiControl.selected tt)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 sext 58(cat(extract 6 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 intro Pattern. have Tag:=selected_tag view Pattern.
 have[Mask Literal]:=DUTCAndiDestination.DUTCAndiDestination.low_bits tt(erefl true).
 have Bits:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2 _ _ _ Mask Pattern.
 rewrite(low_low _ (erefl true:2<=32))Literal in Bits.
 have WordBits:low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;false].
 { rewrite -(low_low _ (erefl true:2<=32))(ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low view)(low_low _ (erefl true:2<=32)). exact Bits. }
 have Plain:DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed.
   have Extract:extract 1 0(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) by symmetry;exact(@low_as_extract 2 _ (erefl true:0<2)).
   by rewrite Extract WordBits. }
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false)(selected_lookup _ Tag Plain). reflexivity.
Qed.
Print Assumptions actual_immediate.
End DUTCAndiImmediate.
