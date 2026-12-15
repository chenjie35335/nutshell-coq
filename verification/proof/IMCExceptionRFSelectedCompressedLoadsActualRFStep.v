From NutProof Require IMCExceptionFullLoadRF IMCExceptionPartialWordRF IMCExceptionRFActualReadStrictDataHead IMCExceptionRFTurn.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceCompressedLoadReadValid.
Module IMCExceptionRFSelectedCompressedLoadsActualRFStep.








Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_joint_step op choices inputs initial before after records events:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionRFTurn.IMCExceptionRFTurn.turn choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger IH Load Selected Reset.
 have Read:=ReferenceCompressedLoadReadValid.ReferenceCompressedLoadReadValid.actual_read_valid(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)op Load Selected.
 have[owner[issue[captured[value[Records[Token[WB RecordedAfter]]]]]]]:=IMCExceptionRFActualReadStrictDataHead.IMCExceptionRFActualReadStrictDataHead.actual_head choices inputs initial before after records Initialize Along Domain Past Link Evaluate Read Reset.
 rewrite Records in Past.
 destruct op;try discriminate Load.
 - exact(IMCExceptionPartialWordRF.IMCExceptionPartialWordRF.actual_head_joint_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW choices inputs initial before after captured value[::]events owner Initialize Along (proj1 Domain) (proj1 (proj2 (proj2 Domain))) Past Link Evaluate Ledger IH Logic.eq_refl Selected Reset Token WB).
 - exact(IMCExceptionFullLoadRF.IMCExceptionFullLoadRF.actual_head_joint_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD choices inputs initial before after captured value[::]events owner Initialize Along (proj1 Domain) Past Link Evaluate Ledger IH Logic.eq_refl Selected Reset Token WB).
 - exact(IMCExceptionPartialWordRF.IMCExceptionPartialWordRF.actual_head_joint_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP choices inputs initial before after captured value[::]events owner Initialize Along (proj1 Domain) (proj1 (proj2 (proj2 Domain))) Past Link Evaluate Ledger IH Logic.eq_refl Selected Reset Token WB).
 - exact(IMCExceptionFullLoadRF.IMCExceptionFullLoadRF.actual_head_joint_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP choices inputs initial before after captured value[::]events owner Initialize Along (proj1 Domain) Past Link Evaluate Ledger IH Logic.eq_refl Selected Reset Token WB).
Qed.
End IMCExceptionRFSelectedCompressedLoadsActualRFStep.
