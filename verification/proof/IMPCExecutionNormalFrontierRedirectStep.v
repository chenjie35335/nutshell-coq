From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCNormalSuccessorFrontier IMRedirectActualReceipt.
Module IMPCExecutionNormalFrontierRedirectStep.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module NT:=IMPCExecutionNormalTransition.IMPCExecutionNormalTransition.
Module SF:=IMPCNormalSuccessorFrontier.IMPCNormalSuccessorFrontier.
Theorem actual choices inputs initial before after records
 (old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)before)
 (next:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)after):
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(Prefix.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(Debt.point_store choices after))=true ->
 Store.acc 46584%num(Debt.point_store choices before)=[::true] ->
 NT.cells _ _ _ _ next=[::] ->NT.cursor _ _ _ _ next=low 39(Store.acc 46586%num(Debt.point_store choices before)) ->
 NT.replay_pair _ _ _ _ next=E.advance choices before after(NT.replay_pair _ _ _ _ old).1(NT.replay_pair _ _ _ _ old).2 ->
 SF.carries choices initial(Prefix.samples inputs)after next.
Proof.
 move=>Run Link Eval Core AfterCore Redirect Cells Cursor Replay.
 have[owner[receipt[Retire[Receipt[_[_[Target _]]]]]]]:=IMRedirectActualReceipt.IMRedirectActualReceipt.actual_receipt choices inputs initial before records Run Core Redirect.
 change(SF.entry choices initial(Prefix.samples inputs)after(NT.replay_pair _ _ _ _ next).1(NT.replay_pair _ _ _ _ next).2(NT.cells _ _ _ _ next)(NT.cursor _ _ _ _ next)(IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.pending_causes(IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ next))).
 rewrite Replay/E.advance AfterCore Retire Receipt Cells/SF.entry /=.
 split;first reflexivity. right. apply SF.redirect_birth.
 - exists before,records,owner. exact(conj Run(conj Link(conj Eval(conj Retire(conj Receipt(conj Redirect(f_equal(low 39)Target))))))).
 - rewrite Cursor(low_low _(leqnn 39))Target. reflexivity.
Qed.
Print Assumptions actual.
End IMPCExecutionNormalFrontierRedirectStep.
