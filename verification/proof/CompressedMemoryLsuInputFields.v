From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CompressedMemoryDecodeSelection CompressedMemoryRawSourceFields CompressedMemoryImmediateFields DUTMemoryZeroWriteOperandDecode DUTRVCDecodedRegisters DUTRawRegisterSource ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module CompressedMemoryLsuInputFields.
Definition source_index op word:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSD=>cat(extract 9 7 word)(from_nat 2 1)|_=>from_nat 5 2 end.
Definition data_index op word:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSD=>cat(extract 4 2 word)(from_nat 2 1)|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSWSP|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSDSP=>extract 6 2 word|_=>zeros 5 end.
Lemma prime_decoded word hi lo:hi-lo+1=3 ->
 LoCircuit.LoCircuit.fit(Fuint 5)(from_nat 4(8+to_nat(LoCircuit.LoCircuit.fit(Fuint 3)(extract hi lo word))))=cat(extract hi lo word)(from_nat 2 1).
Proof.
 move=>Three. have Width:size(extract hi lo word)=3 by rewrite size_extract Three.
 move:(extract hi lo word)Width=>index IndexWidth.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 index IndexWidth).
 destruct index as[|a[|b[|c[|d rest]]]];try discriminate IndexWidth.
 destruct a,b,c;reflexivity.
Qed.
Lemma decoded_index op word:
 LoCircuit.LoCircuit.fit(Fuint 5)(DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.source_tag op)word)=source_index op word.
Proof. destruct op;try reflexivity;exact(prime_decoded word 9 7 Logic.eq_refl). Qed.
Lemma decoded_data op word:
 (if CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op then LoCircuit.LoCircuit.fit(Fuint 5)(DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.second_tag op)word)else zeros 5)=data_index op word.
Proof.
 destruct op;try reflexivity.
 - exact(prime_decoded word 4 2 Logic.eq_refl).
 - exact(prime_decoded word 4 2 Logic.eq_refl).
 - change(LoCircuit.LoCircuit.fit(Fuint 5)(LoCircuit.LoCircuit.fit(Fuint 5)(extract 6 2 word))=extract 6 2 word). rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _(size_extract 6 2 word)).
 - change(LoCircuit.LoCircuit.fit(Fuint 5)(LoCircuit.LoCircuit.fit(Fuint 5)(extract 6 2 word))=extract 6 2 word). rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _(size_extract 6 2 word)).
Qed.
Theorem actual_lsu_fields {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 Store.acc 3349%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op] /\
 Store.acc 3345%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=source_index op(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 3344%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=data_index op(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.immediate op(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op].
Proof.
 move=>Pattern FU.
 have Clear:=DUTMemoryZeroWriteOperandDecode.DUTMemoryZeroWriteOperandDecode.lsu_input_no_fault view FU.
 have[K1 K2]:=CompressedMemoryRawSourceFields.CompressedMemoryRawSourceFields.normal_source_kinds view op Pattern Clear.
 have[Index1 Index2]:=CompressedMemoryRawSourceFields.CompressedMemoryRawSourceFields.normal_indices view op Pattern Clear.
 rewrite decoded_index in Index1. rewrite decoded_data in Index2.
 have Immediate:=CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.actual_immediate view op Pattern.
 have Wen:=CompressedMemoryRawSourceFields.CompressedMemoryRawSourceFields.actual_write_port view op Pattern. rewrite Clear /= in Wen.
 exact(conj Clear(conj K1(conj K2(conj Index1(conj Index2(conj Immediate Wen)))))).
Qed.
End CompressedMemoryLsuInputFields.
