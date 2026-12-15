From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTLSUClassNonzero DUTBitwiseFunctionSelection.
Module IMCExceptionNonCSRDecode.
Import DUTLSUClassNonzero.DUTLSUClassNonzero.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.

(* Every non-CSR row has a nonzero instruction class. This includes FU0,
   FU2 and FU4 as well as the previously proved LSU case. The fault
   substitution and the decoder default both route to FU3. *)
Lemma certificate:all(fun row=>(row.2.1!=from_nat 3 3)==>(row.2.2!=0))rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma nonzero rs store:
 all(fun row=>(row.2.1!=from_nat 3 3)==>(row.2.2!=0))rs ->
 fu_priority rs store!=from_nat 3 3 -> class_priority rs store!=0.
Proof.
 elim:rs=>[|row rs IH].
 - move=>_ Hit. discriminate Hit.
 - rewrite /fu_priority /class_priority /=. move/andP=>[Head Tail] Hit.
   case Branch:(is_zero(Store.acc row.1 store))in Hit |- *.
   + exact(IH Tail Hit).
   + exact(implyP Head Hit).
Qed.
Section Decoder.
Context {choices phase previous inputs states}(view:edge_view choices phase previous inputs states).
Local Notation d := (lane_store view).
Theorem noncsr_row :
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num d)!=from_nat 3 3 ->
 is_zero(Store.acc 50659%num d)=true /\
 exists tag,tag<16 /\ tag!=0 /\ Store.acc 50658%num d=from_nat 4 tag.
Proof.
 move=>FU.
 rewrite (DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)
   (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)
   !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent fit_uint_low in FU.
 have [_ [_ Actual]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view. rewrite Actual in FU.
 unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 in FU.
 case Fault:(is_zero(Store.acc 50656%num d))in FU;last discriminate FU.
 split.
 - have [_ Same]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
   by rewrite Same in Fault.
 - rewrite -same_fu in FU. exists(class_priority rows d).
   split;first exact(priority_bound rows _ row_bound_certificate).
   split;first exact(nonzero rows _ certificate FU).
   rewrite same_class. exact(DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view).
Qed.
Theorem noncsr_fields :
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num d)!=from_nat 3 3 ->
 forall field,field<16 ->
 Store.acc(CSRExceptionQueueWrite.CSRExceptionQueueWrite.input0_field field)d=[::false].
Proof.
 move=>FU field Field. have [Clear [tag [Bound [Nonzero Decoded]]]]:=noncsr_row FU.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num d=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num d)))in Equation.
 rewrite Decoded in Equation.
 have ClassBound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num d).
 have Tags:=f_equal to_nat Equation.
 rewrite (@to_nat_from_nat_bounded 4 tag Bound)(@to_nat_from_nat_bounded 4 _ ClassBound)in Tags.
 have Tag:DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false d=tag.
 { unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag,
   DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class,
   DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
   by rewrite Clear -Tags. }
 have Legal:=DUTLSUExceptionCaptureLegal.DUTLSUExceptionCaptureLegal.actual_nonzero_class_clear view tag Bound Nonzero Tag.
 rewrite (DUTDecoderSourceFault.DUTDecoderSourceFault.fault_characterization view) in Clear.
 have Parts:is_zero(Store.acc 48372%num d)=true /\ is_zero(Store.acc 48497%num d)=true.
 { destruct(is_zero(Store.acc 48349%num d)),(is_zero(Store.acc 48372%num d)),
   (is_zero(Store.acc 48497%num d));cbn in Clear;try discriminate;split;reflexivity. }
 destruct Parts as[PF Access].
 rewrite(CSRExceptionCaptureFields.CSRExceptionCaptureFields.actual_inputs view field Field).
 unfold CSRExceptionCaptureFields.CSRExceptionCaptureFields.remaining.
 rewrite (DUTLSUExceptionCaptureFields.DUTLSUExceptionCaptureFields.fit_zero _ PF)
         (DUTLSUExceptionCaptureFields.DUTLSUExceptionCaptureFields.fit_zero _ Access) Legal.
 case(field==3);case(field==13);case(field==14);reflexivity.
Qed.
End Decoder.
End IMCExceptionNonCSRDecode.
