From NutProof Require IMCExceptionRFSelectedLDActualRFStep IMCExceptionRFSelectedNarrowActualRFStep IMCExceptionRFTurn.

From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadLDConditionalLocalStep IMCCompressedLoadObservationControl IMStrictLinkedCheckerWindow LoadNarrowReferenceReadKnownWB ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module IMCExceptionRFSelectedAllLoadsActualRFStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_joint_step n choices inputs initial before after records events:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionRFTurn.IMCExceptionRFTurn.turn choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 n<7 ->is_zero(Store.acc(ReferenceIMLoadSelection.ReferenceIMLoadSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger IH Bound Selected Reset.
 destruct n as[|[|[|[|[|[|[|n]]]]]]];try discriminate Bound.
 - exact(IMCExceptionRFSelectedNarrowActualRFStep.IMCExceptionRFSelectedNarrowActualRFStep.actual_joint_step DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
 - exact(IMCExceptionRFSelectedNarrowActualRFStep.IMCExceptionRFSelectedNarrowActualRFStep.actual_joint_step DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
 - exact(IMCExceptionRFSelectedNarrowActualRFStep.IMCExceptionRFSelectedNarrowActualRFStep.actual_joint_step DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
 - exact(IMCExceptionRFSelectedLDActualRFStep.IMCExceptionRFSelectedLDActualRFStep.actual_joint_step choices inputs initial before after records events Initialize Along Domain Past Link Evaluate Ledger IH Selected Reset).
 - exact(IMCExceptionRFSelectedNarrowActualRFStep.IMCExceptionRFSelectedNarrowActualRFStep.actual_joint_step DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
 - exact(IMCExceptionRFSelectedNarrowActualRFStep.IMCExceptionRFSelectedNarrowActualRFStep.actual_joint_step DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
 - exact(IMCExceptionRFSelectedNarrowActualRFStep.IMCExceptionRFSelectedNarrowActualRFStep.actual_joint_step DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
Qed.
End IMCExceptionRFSelectedAllLoadsActualRFStep.
