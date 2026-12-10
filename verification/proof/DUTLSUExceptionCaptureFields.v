From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTLSUExceptionCaptureLegal CSRExceptionCaptureFields DUTLSUDecoderNoFault DUTDecoderSourceFault.
Module DUTLSUExceptionCaptureFields.
Lemma fit_zero word : is_zero word=true -> LoCircuit.LoCircuit.fit(Fuint 1) word=[::false].
Proof. move=>Zero. rewrite(is_zero_zeros Zero)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_zeros. reflexivity. Qed.
Theorem actual_inputs_clear {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) tag :
 tag < 16 -> tag != 0 ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view)=tag ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 forall field,field < 16 ->
 Store.acc(CSRExceptionQueueWrite.CSRExceptionQueueWrite.input0_field field)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Bound Nonzero Class FU field Field.
 have Legal:=DUTLSUExceptionCaptureLegal.DUTLSUExceptionCaptureLegal.actual_nonzero_class_clear view tag Bound Nonzero Class.
 have Fault:=DUTLSUDecoderNoFault.DUTLSUDecoderNoFault.lsu_input_no_fault view FU.
 have Sources:=DUTDecoderSourceFault.DUTDecoderSourceFault.fault_characterization view.
 have Parts:is_zero(Store.acc 48372%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 48497%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Sources in Fault.
   destruct(is_zero(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
   (is_zero(Store.acc 48372%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
   (is_zero(Store.acc 48497%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));cbn in Fault;try discriminate;split;reflexivity. }
 destruct Parts as[PF Access].
 rewrite(CSRExceptionCaptureFields.CSRExceptionCaptureFields.actual_inputs view field Field).
 unfold CSRExceptionCaptureFields.CSRExceptionCaptureFields.remaining.
 rewrite (fit_zero _ PF)(fit_zero _ Access)Legal.
 case(field==3);case(field==13);case(field==14);reflexivity.
Qed.
Print Assumptions actual_inputs_clear.
Theorem actual_decoded_inputs_clear {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) tag :
 tag < 16 -> tag != 0 ->
 Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 tag ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 forall field,field < 16 ->
 Store.acc(CSRExceptionQueueWrite.CSRExceptionQueueWrite.input0_field field)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Bound Nonzero Decoded FU.
 have Clear:=DUTLSUDecoderNoFault.DUTLSUDecoderNoFault.lsu_input_no_fault view FU.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation.
 have ClassBound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Tags:=f_equal to_nat Equation. rewrite(@to_nat_from_nat_bounded 4 tag Bound)(@to_nat_from_nat_bounded 4 _ ClassBound)in Tags.
 have Tag:DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view)=tag.
 { unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag,DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class,DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id,DUTRawRegisterSource.DUTRawRegisterSource.instruction. by rewrite Clear -Tags. }
 exact(actual_inputs_clear view tag Bound Nonzero Tag FU).
Qed.
Print Assumptions actual_decoded_inputs_clear.
End DUTLSUExceptionCaptureFields.
