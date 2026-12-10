From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTBitwiseFunctionSelection ReferenceDUTBitwiseFunction MInstructionCaptureFUCause DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0 DUTRawRegisterIndex WordAddCaptureCausality.
Module IMBitwiseCapture.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.
Module S:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.
Module G:=ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.
Definition pattern f word:Prop:=andB(low 32 word)(B.mask32(B.selected f))=B.literal32(B.selected f).
Lemma pattern_fit f word:pattern f(C.fit(Fuint 64)word)<->pattern f word.
Proof. unfold pattern. rewrite P.fit_uint_low(low_low _ (erefl true:32<=64)). reflexivity. Qed.
Theorem input_fu_clear {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)f:
 G.ordinary f=true ->pattern f(Store.acc 3388%num(A.lane_store view)) ->MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(A.lane_store view) ->C.fit(Fuint 3)(Store.acc 3347%num(A.lane_store view))=from_nat 3 0.
Proof.
 move=>Ordinary Pattern Clear.
 have CP:S.pattern(B.selected f)(A.lane_store view).
 { unfold S.pattern. unfold pattern in Pattern.
   rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)P.fit_uint_low(low_low _ (erefl true:32<=64))in Pattern. exact Pattern. }
 have[_ Raw]:=S.complete_fields view f Ordinary CP.
 have Zero:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view)Clear.
 rewrite Zero in Raw.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 have[_[Width _]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 by rewrite(P.fit_at_width 3 _ Width)Raw.
Qed.
End IMBitwiseCapture.
