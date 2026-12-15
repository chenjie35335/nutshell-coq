From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestor IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCExecutionNormalTransition IMCPCExpectedCursorLedger IMCPCGeneratedCausalLedger IMCPCNormalSuccessorFrontier IMCRedirectActualReceipt LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge.

Module IMCPCExecutionNormalFrontierRedirectStep.
Theorem actual choices inputs initial before after records
 (old:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)
 (next:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after):
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::true] ->
 IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cells _ _ _ _ next=[::] ->IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cursor _ _ _ _ next=low 39(Store.acc 46586%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)) ->
 IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.replay_pair _ _ _ _ next=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.replay_pair _ _ _ _ old).1(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.replay_pair _ _ _ _ old).2 ->
 IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next.
Proof.
 move=>Run Link Eval Core AfterCore Redirect Cells Cursor Replay.
 have[owner[receipt[Retire[Receipt[_[_[Target _]]]]]]]:=IMCRedirectActualReceipt.IMCRedirectActualReceipt.actual_receipt choices inputs initial before records Run Core Redirect.
 change(IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.replay_pair _ _ _ _ next).1(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.replay_pair _ _ _ _ next).2(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cells _ _ _ _ next)(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cursor _ _ _ _ next)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ next))).
 rewrite Replay/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance AfterCore Retire Receipt Cells/IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry /=.
 split;first reflexivity. right. apply IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.redirect_birth.
 - exists before,records,owner. exact(conj Run(conj Link(conj Eval(conj Retire(conj Receipt(conj Redirect(f_equal(low 39)Target))))))).
 - rewrite Cursor(low_low _(leqnn 39))Target. reflexivity.
Qed.
End IMCPCExecutionNormalFrontierRedirectStep.
