From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTBitwiseFunctionSelection MInstructionCaptureFUCause DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0 DUTRawRegisterIndex.
Module IMBitwiseCapture.







Definition pattern f word:Prop:=andB(low 32 word)(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.mask32(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f))=NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.literal32(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f).
Lemma pattern_fit f word:pattern f(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)<->pattern f word.
Proof. unfold pattern. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64)). reflexivity. Qed.
Theorem input_fu_clear {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f:
 NutProof.ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->pattern f(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0.
Proof.
 move=>Ordinary Pattern Clear.
 have CP:NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { unfold NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern. unfold pattern in Pattern.
   rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))in Pattern. exact Pattern. }
 have[_ Raw]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.complete_fields view f Ordinary CP.
 have Zero:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view)Clear.
 rewrite Zero in Raw.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 have[_[Width _]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Width)Raw.
Qed.
End IMBitwiseCapture.
