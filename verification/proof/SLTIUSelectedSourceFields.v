From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseImmediateI SLTIUInstructionClassDecode SLTUFunctionFaultClear CSRRegisterSourceKindWord DecoderMaskProjection DUTDecodedInstructionSources.
Module SLTIUSelectedSourceFields.
Module D:=SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Module S:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pattern_fit word:D.pattern(LoCircuit.LoCircuit.fit(Fuint 64)word)<->D.pattern word.
Proof.
 unfold D.pattern. rewrite MstatusBitProjection.MstatusBitProjection.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 rewrite(low_low _ (leqnn 64)). reflexivity.
Qed.
Lemma pattern_low2 word:D.pattern word ->low 2 word=[::true;true].
Proof.
 move=>/eqP Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite(low_low _ (Logic.eq_refl true:2<=64))
 (DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 word D.mask Logic.eq_refl) in Low.
 change([::true;true]=low 2 word)in Low. exact(Logic.eq_sym Low).
Qed.
Lemma noncompressed second store:D.pattern(Store.acc(R.instruction second)store) ->R.is_compressed second store=false.
Proof.
 move=>Pattern. rewrite /R.is_compressed /R.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2(pattern_low2 _ Pattern). reflexivity.
Qed.
Theorem actual_source_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)second:
 D.pattern(Store.acc(R.instruction second)(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc(SLTUFunctionFaultClear.SLTUFunctionFaultClear.function_id second)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 3 ->
 S.selected1 second(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(extract 19 15(R.instruction_word second(ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 S.selected2 second(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=>Pattern Function.
 have Clear:=SLTUFunctionFaultClear.SLTUFunctionFaultClear.selected_comparison_fault_clear view second Function.
 have Class:=D.actual_class view second Pattern Clear.
 have Plain:=noncompressed second _ Pattern.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(S.class_tag second(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(S.class_tag second(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Class.
 unfold S.selected1,S.selected2. rewrite PC Imm Plain. split;first reflexivity. vm_compute. reflexivity.
Qed.
Theorem actual_immediate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)second:
 D.pattern(Store.acc(R.instruction second)(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc(SLTUFunctionFaultClear.SLTUFunctionFaultClear.function_id second)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 3 ->
 Store.acc(if second then 2891%num else 3333%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(extract 31 20(R.instruction_word second(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Pattern Function.
 have Clear:=SLTUFunctionFaultClear.SLTUFunctionFaultClear.selected_comparison_fault_clear view second Function.
 have Class:=D.actual_class view second Pattern Clear.
 have Plain:=noncompressed second _ Pattern.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view second).
 apply DUTBitwiseImmediateI.DUTBitwiseImmediateI.normal_i_lookup;last exact Plain.
 exact Class.
Qed.
Print Assumptions actual_source_fields.
Print Assumptions actual_immediate.
End SLTIUSelectedSourceFields.
