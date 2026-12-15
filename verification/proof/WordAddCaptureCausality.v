From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ADDWCaptureFunctionFields ADDIWCaptureFunctionFields ADDWSelectedSourceFields ADDIWSelectedSourceFields ReferenceADDWThreeViewIndices ReferenceADDIWThreeViewFields ReferenceADDIWUnblocked CaptureFunction96Fault MInstructionCaptureFUCause DUTDecoderFaultWriteMask CSRRegisterSourceKindRoute DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic.
Module WordAddCaptureCausality.



Inductive operation:=OpADDW|OpADDIW.
Definition guard op:VarOrder.T:=match op with OpADDW=>29398%num|OpADDIW=>30189%num end.
Definition pattern op word:Prop:=match op with OpADDW=>ADDWInstructionClassDecode.ADDWInstructionClassDecode.pattern word|OpADDIW=>ADDIWInstructionClassDecode.ADDIWInstructionClassDecode.pattern word end.
Definition frontend_clear:=MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear.
Lemma pattern_fit op word:pattern op(LoCircuit.LoCircuit.fit(Fuint 64)word)<->pattern op word.
Proof. destruct op;[exact(ADDWSelectedSourceFields.ADDWSelectedSourceFields.pattern_fit word)|exact(ADDIWSelectedSourceFields.ADDIWSelectedSourceFields.pattern_fit word)]. Qed.
Theorem active_fields {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 destruct op;move=>Active.
 - have[Valid[Accept _]]:=ReferenceADDWSourceIndices.ReferenceADDWSourceIndices.active_instruction view Active. exact(conj Valid Accept).
 - have[Valid[Accept _]]:=ReferenceADDIWUnblocked.ReferenceADDIWUnblocked.active_instruction view Active. exact(conj Valid Accept).
Qed.
Theorem selected_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (ex:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(wb:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)(reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)op:
 is_zero(Store.acc(guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->pattern op(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex)).
Proof.
 move=>Active. have[_ Accept]:=active_fields reference op Active.
 destruct op.
 - exact(ReferenceADDWThreeViewIndices.ReferenceADDWThreeViewIndices.selected_three_view_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 ex wb reference Active).
 - exact(ReferenceADDIWThreeViewFields.ReferenceADDIWThreeViewFields.selected_three_view_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 ex wb reference Active Accept).
Qed.
Theorem capture_controls {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 (if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 7 96 else from_nat 7 0) /\
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 (if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 0 else from_nat 3 3) /\
 (is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true <->frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 (is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 3343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]).
Proof.
 move=>Pattern.
 have Base:Store.acc 50652%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 96 /\Store.acc 50655%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
 { destruct op;[exact(ADDWCaptureFunctionFields.ADDWCaptureFunctionFields.base_fields view Pattern)|exact(ADDIWCaptureFunctionFields.ADDIWCaptureFunctionFields.base_fields view Pattern)]. }
 have[Function FU]:=CaptureFunction96Fault.CaptureFunction96Fault.complete_fields view Base.
 split.
 - rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false). exact Function.
 - split.
   + rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
     have[_[Width _]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
     by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Width)FU.
   + split;first exact(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view).
     exact(DUTDecoderFaultWriteMask.DUTDecoderFaultWriteMask.fault_masks_first_capture view).
Qed.
End WordAddCaptureCausality.
