From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorActualStep IMPCJointHeadInterface PipelineResetCoherence IMStrictCheckerOwnerWindow IMPCExpectedCursorQuietStep IMPCExpectedNonBRUStep IMPCExpectedBranchStep IMPCExpectedJALStep IMPCExpectedJALRStep WBIssueStoreOrigin IMBankMemoryObservationStep.
Module IMPCHeadExpectedCursorStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module Quiet:=IMPCExpectedCursorQuietStep.IMPCExpectedCursorQuietStep.
Module NonBRU:=IMPCExpectedNonBRUStep.IMPCExpectedNonBRUStep.
Module Branch:=IMPCExpectedBranchStep.IMPCExpectedBranchStep.
Module JAL:=IMPCExpectedJALStep.IMPCExpectedJALStep.
Module JALR:=IMPCExpectedJALRStep.IMPCExpectedJALRStep.
Module BrSource:=BranchThreeViewIndexedOperands.BranchThreeViewIndexedOperands.
Module JRSource:=IMJALRNormalizedSavedSuccessor.IMJALRNormalizedSavedSuccessor.Sources.
Module Bank:=IMBankMemoryObservationStep.IMBankMemoryObservationStep.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module RV:=RFIndexedView.RFIndexedView.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module B:=IMPCExpectedCursorActualStep.IMPCExpectedCursorActualStep.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Head:=IMPCJointHeadInterface.IMPCJointHeadInterface.
Module W:=IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.
Theorem actual_from_joint choices inputs initial before after records
 (joint:Head.view choices initial(Prefix.samples inputs)before):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (forall c,List.In c(Head.cells _ _ _ _ joint) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 E.reference_match choices after(E.advance choices before after(Head.expected _ _ _ _ joint)(Head.last_retired _ _ _ _ joint)).1.
Proof.
 move=>Init Domain Past Link Eval Compatible BeforeRF.
 case Reset:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))).
 - apply(B.actual_from_bank choices inputs initial before after records _ _ Init Domain Past Link Eval (Head.expected_reference _ _ _ _ joint));last exact BeforeRF.
   move=>owner receipt Retire Receipt.
   have WBReset:is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before)))=true.
   { unfold E.retire_owner in Retire.
     case Z:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Retire;first exact Z.
     discriminate Retire. }
   have WB:T.wb_token(P.tokens choices before)=Some owner.
   { move:Retire. by rewrite/E.retire_owner WBReset. }
   have Core:is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true.
   { have [_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices (F.Cycle(P.cycle choices before))(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.actual choices before).
     by rewrite -Same. }
   have Checker:T.checker_token(P.tokens choices after)=Some owner by rewrite(W.checker_tokens _ _ _ _ _ Link)WBReset WB.
   have Observed:J.wb_observed choices initial(Prefix.samples inputs)before owner.
   { exists after. eexists. split;first exact(S.next choices initial(Prefix.samples inputs)before after records Past Link Eval).
     split;first exact Link. split;[exact Checker|exact Reset]. }
   have PC:=Head.observed_writeback_pc choices initial(Prefix.samples inputs)before joint owner Core WB Observed Compatible.
   unfold E.actual_receipt in Receipt.
   case At:(P.stores choices before owner)=>[issue|]in Receipt;last discriminate Receipt.
   move:Receipt=>[= <-]. exact PC.
 - exact(Quiet.actual_reset choices before after _ _ Reset).
Qed.
End IMPCHeadExpectedCursorStep.
