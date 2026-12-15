From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorActualStep IMCPCJointHeadInterface PipelineResetCoherence IMStrictCheckerOwnerWindow IMCPCExpectedCursorQuietStep WBIssueStoreOrigin.
Module IMCPCHeadExpectedCursorStep.



















Theorem actual_from_joint choices inputs initial before after records
 (joint:IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (forall c,List.In c(IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ joint) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before c) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices after(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ joint)(IMCPCJointHeadInterface.IMCPCJointHeadInterface.last_retired _ _ _ _ joint)).1.
Proof.
 move=>Init Domain Past Link Eval Compatible BeforeRF.
 case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))).
 - apply(IMCPCExpectedCursorActualStep.IMCPCExpectedCursorActualStep.actual_from_bank choices inputs initial before after records _ _ Init Domain Past Link Eval (IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected_reference _ _ _ _ joint));last exact BeforeRF.
   move=>owner receipt Retire Receipt.
   have WBReset:is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
   { unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire.
     case Z:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Retire;first exact Z.
     discriminate Retire. }
   have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
   { move:Retire. by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner WBReset. }
   have Core:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
   { have [_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices (LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
     by rewrite -Same. }
   have Checker:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner by rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link)WBReset WB.
   have Observed:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner.
   { exists after. eexists. split;first exact(LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval).
     split;first exact Link. split;[exact Checker|exact Reset]. }
   have PC:=IMCPCJointHeadInterface.IMCPCJointHeadInterface.observed_writeback_pc choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before joint owner Core WB Observed Compatible.
   unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt in Receipt.
   case At:(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before owner)=>[issue|]in Receipt;last discriminate Receipt.
   move:Receipt=>[= <-]. exact PC.
 - exact(IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.actual_reset choices before after _ _ Reset).
Qed.
End IMCPCHeadExpectedCursorStep.
