From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMFetchActivePendingHistory IMFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCFNoCaptureSpan IMWeakPCFrontier IMNoExceptionExecutionDomain.
From NutProof Require IMPCJointInvariantDraft.
From NutProof Require IMPCJointHeadInterface.
From NutProof Require IMPCJointSchema.
Module IMPCSchemaHeadView.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Import J.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Reach:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Width:=IMWeakPCFrontier.IMWeakPCFrontier.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PH:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.

Module Head:=IMPCJointHeadInterface.IMPCJointHeadInterface.
Module K:=IMPCJointSchema.IMPCJointSchema.
Import K.
Definition view_of choices initial whole current proof_origin(state:joint choices initial whole current proof_origin):
 Head.view choices initial whole current.
Proof.
 refine({|Head.expected:=expected _ _ _ _ _ state;
 Head.last_retired:=last_retired _ _ _ _ _ state;
 Head.actual_effect_replay:=actual_effect_replay _ _ _ _ _ state;
 Head.expected_reference:=expected_reference _ _ _ _ _ state;
 Head.cells:=cells _ _ _ _ _ state;
 Head.writeback_source:=writeback_source _ _ _ _ _ state|}).
 move=>Reset c rest Cells.
 have Chain:=captured_pc_chain _ _ _ _ _ state Reset.
 rewrite Cells /= in Chain. have[First _]:=Chain.
 destruct First as[Good|[cause[Member[Bad Explains]]]];first by left.
 right. exists cause. exact(conj Member Bad).
Defined.
Print Assumptions view_of.
End IMPCSchemaHeadView.
