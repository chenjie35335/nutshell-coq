From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionCaptureNormal MInstructionFunctionFields DUTDecoderSourceFault DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0.
Module MInstructionCaptureFUCause.




Definition frontend_clear(store:Store.t):Prop:=
 is_zero(Store.acc 48349%num store)=true /\
 is_zero(Store.acc 48372%num store)=true /\
 is_zero(Store.acc 48497%num store)=true.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem capture_clear_iff:
 is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true <->frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 unfold frontend_clear. rewrite(DUTDecoderSourceFault.DUTDecoderSourceFault.fault_characterization view).
 destruct(is_zero(Store.acc 48349%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc 48372%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc 48497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));cbn;intuition discriminate.
Qed.
(* The fault branch remains visible. No capture fault-clear condition is an
   input premise: ordinary M decode is FU2, fault substitution is FU3. *)
Theorem capture_input_fu op:
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 2 else from_nat 3 3.
Proof.
 move=>Pattern.
 have[_ FU]:=MInstructionCaptureNormal.MInstructionCaptureNormal.complete_fields view op
 (MInstructionFunctionFields.MInstructionFunctionFields.base_fields view op Pattern).
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)
 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 have[_[Width _]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Width)FU.
Qed.
Theorem capture_input_fu_two_iff op:
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 (LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 2 <->
 frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern. rewrite -(capture_clear_iff)(capture_input_fu op Pattern).
 case:(is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));split;move=>Same;try reflexivity;discriminate Same.
Qed.
Theorem capture_fault_default_fu op:
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 3.
Proof. move=>Pattern Fault. by rewrite(capture_input_fu op Pattern)Fault. Qed.
End Actual.
Print Assumptions capture_input_fu.
Print Assumptions capture_input_fu_two_iff.
Print Assumptions capture_fault_default_fu.
End MInstructionCaptureFUCause.
