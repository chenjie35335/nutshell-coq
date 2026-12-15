From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require AUIPCCaptureFunctionFields JALCaptureFunctionFields JALRCaptureFunctionFields AUIPCSelectedSourceFields JALPatternBits JALRPatternBits ReferenceAUIPCInstructionFields ReferenceJALInstructionFields ReferenceJALRInstructionFields ReferenceAUIPCThreeViewFields ReferenceJALThreeViewFields ReferenceJALRThreeViewFields DUTBitwiseFunctionSelection MInstructionCaptureFUCause DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0.
Module IMPCArithmeticCapture.




Inductive operation:=OpAUIPC|OpJAL|OpJALR.
Definition pattern op word:Prop:=match op with
|OpAUIPC=>AUIPCInstructionClassDecode.AUIPCInstructionClassDecode.pattern word
|OpJAL=>JALInstructionClassDecode.JALInstructionClassDecode.pattern word
|OpJALR=>JALRInstructionClassDecode.JALRInstructionClassDecode.pattern word end.
Definition guard op:VarOrder.T:=match op with OpAUIPC=>33911%num|OpJAL=>33018%num|OpJALR=>32893%num end.
Lemma pattern_fit op word:pattern op(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)<->pattern op word.
Proof. destruct op.
 - exact(AUIPCSelectedSourceFields.AUIPCSelectedSourceFields.pattern_fit word).
 - exact(JALPatternBits.JALPatternBits.pattern_fit word).
 - exact(JALRPatternBits.JALRPatternBits.pattern_fit word).
Qed.
Theorem active_fields {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. destruct op;move=>Selected.
 - exact(proj1(ReferenceAUIPCInstructionFields.ReferenceAUIPCInstructionFields.active_instruction view Selected)).
 - exact(proj1(ReferenceJALInstructionFields.ReferenceJALInstructionFields.active_instruction view Selected)).
 - exact(proj1(ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.active_instruction view Selected)).
Qed.
Theorem selected_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (ex:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(wb:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)(reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)op:
 is_zero(Store.acc(guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->pattern op(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex)).
Proof. destruct op;move=>Selected.
 - exact(ReferenceAUIPCThreeViewFields.ReferenceAUIPCThreeViewFields.selected_three_view_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 ex wb reference Selected).
 - exact(ReferenceJALThreeViewFields.ReferenceJALThreeViewFields.selected_three_view_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 ex wb reference Selected).
 - exact(ReferenceJALRThreeViewFields.ReferenceJALRThreeViewFields.selected_three_view_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 ex wb reference Selected).
Qed.
Theorem input_fu_clear {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0.
Proof.
 move=>Pattern Clear.
 have NormalFU:Store.acc 50655%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
 { destruct op.
   - exact(proj2(AUIPCCaptureFunctionFields.AUIPCCaptureFunctionFields.base_fields view Pattern)).
   - exact(proj2(JALCaptureFunctionFields.JALCaptureFunctionFields.base_fields view Pattern)).
   - exact(proj2(JALRCaptureFunctionFields.JALRCaptureFunctionFields.base_fields view Pattern)). }
 have Zero:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view)Clear.
 have[_ Copy]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have[_[Size Value]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 have[_[NS NV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ NS)NormalFU in NV.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ Size)/DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 -NV Copy Zero in Value.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent Value.
 reflexivity.
Qed.
End IMPCArithmeticCapture.
