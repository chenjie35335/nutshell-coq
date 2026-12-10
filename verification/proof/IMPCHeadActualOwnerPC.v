From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCJointHeadInterface PipelineResetCoherence IMStrictCheckerOwnerWindow.
Module IMPCHeadActualOwnerPC.
Module Head:=IMPCJointHeadInterface.IMPCJointHeadInterface.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module W:=IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.

Theorem actual_observation choices initial whole before after records owner:
 S.execution choices initial whole before records ->
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 T.wb_token(P.tokens choices before)=Some owner ->
 J.wb_observed choices initial whole before owner.
Proof.
 move=>Past Link Eval Core After WB.
 have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle(P.cycle choices before))(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.actual choices before).
 have WBReset:is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before)))=true by rewrite Same.
 have Checker:T.checker_token(P.tokens choices after)=Some owner by rewrite(W.checker_tokens _ _ _ _ _ Link)WBReset WB.
 exists after. eexists. exact(conj(S.next choices initial whole before after records Past Link Eval)(conj Link(conj Checker After))).
Qed.

Theorem actual_owner_pc choices initial whole before after records
 (state:Head.view choices initial whole before)owner:
 S.execution choices initial whole before records ->
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 T.wb_token(P.tokens choices before)=Some owner ->
 (forall c,List.In c(Head.cells _ _ _ _ state) ->J.observed_raw_compatibility choices initial whole before c) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices before)))=low 39(Head.expected _ _ _ _ state).
Proof.
 move=>Past Link Eval Core After WB Compatible.
 exact(Head.observed_writeback_pc choices initial whole before state owner Core WB
 (actual_observation choices initial whole before after records owner Past Link Eval Core After WB)Compatible).
Qed.

Theorem actual_receipt_pc choices initial whole before after records
 (state:Head.view choices initial whole before)owner receipt:
 S.execution choices initial whole before records ->
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 (forall c,List.In c(Head.cells _ _ _ _ state) ->J.observed_raw_compatibility choices initial whole before c) ->
 low 39(E.retired_pc receipt)=low 39(Head.expected _ _ _ _ state).
Proof.
 move=>Past Link Eval After Retire Receipt Compatible.
 have WBReset:is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before)))=true.
 { unfold E.retire_owner in Retire. case Z:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Retire;first exact Z. discriminate Retire. }
 have WB:T.wb_token(P.tokens choices before)=Some owner by move:Retire;rewrite/E.retire_owner WBReset.
 have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle(P.cycle choices before))(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.actual choices before).
 have Core:is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true by rewrite -Same.
 have PC:=actual_owner_pc choices initial whole before after records state owner Past Link Eval Core After WB Compatible.
 unfold E.actual_receipt in Receipt. case At:(P.stores choices before owner)=>[issue|]in Receipt;last discriminate Receipt.
 move:Receipt=>[= <-]. exact PC.
Qed.
Print Assumptions actual_observation.
Print Assumptions actual_owner_pc.
Print Assumptions actual_receipt_pc.
End IMPCHeadActualOwnerPC.
