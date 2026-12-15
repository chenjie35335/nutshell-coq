From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMActualKnownRFProgress IMCNoExceptionActualPoint IMStrictLinkedCheckerWindow.
From NutProof Require IMCExceptionJointStartup IMCExceptionJointIteration IMCExceptionEventStartup.
Module IMCExceptionFirstRelease.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque lo_module_0_stmts Store.acc TE.vtyp.

Theorem step choices reset_sample initial whole input s0
 (view:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle 0) initial input s0)
 (Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
  1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial)
 (First:LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle 0) 1 [::lo_module_0] 0%num [::] initial input false=Some s0)
 (Run:LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole
     (IMCPCNormalFrontierInitialization.IMCPCNormalFrontierInitialization.first_point choices view) [::])
 (after:point choices) :
 let before:=IMCPCNormalFrontierInitialization.IMCPCNormalFrontierInitialization.first_point choices view in
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
   1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after) ->
 IMCExceptionJointIteration.IMCExceptionJointIteration.invariant choices initial whole after /\
 IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial whole (cycle choices after) (wires after).
Proof.
 move=>before Legal Startup Link Eval.
 have Reset:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
    choices initial whole before [::] Startup Run Logic.eq_refl.
 have Hot:is_zero(Store.acc 8902%num (wires before))=false
   by rewrite /wires (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices before)).
 have Initial:=IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial whole before [::] Run.
 have Start:=IMCExceptionEventHistory.IMCExceptionEventHistory.seed choices initial whole (wires before) Initial Hot.
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run Link Eval.
 have Ref:=IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial whole after _ Future.
 change (DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole (cycle choices after) (wires after)) in Ref.
 have Clock:cycle choices after= 1:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link.
 have [second [Same _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ Link.
 have [Off [_ Current]]:=IMCExceptionEventStartup.IMCExceptionEventStartup.first_delay view second Reset.
 rewrite Same in Off,Current.
 have Empty:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=None.
 { rewrite (IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link).
   case:(is_zero(Store.acc 7922%num(wires before)));reflexivity. }
 have Ledger:=ledger_first choices reset_sample initial 0 input s0 view Init First.
 have Bank:=IMActualKnownRFProgress.IMActualKnownRFProgress.idle_actual_step choices initial whole before after [::]
    Link Eval Ledger ltac:(move=>Clear;rewrite Reset in Clear;discriminate Clear) Empty.
 have [next _]:=IMCExceptionJointStartup.IMCExceptionJointStartup.release
    choices reset_sample initial whole input s0 view Init First Run after Legal Link Eval Reset Bank.
 have [events Next]:=IMActualKnownRFProgress.IMActualKnownRFProgress.advance_ledger choices initial whole before after [::] Link Eval Ledger.
 split.
 - exists next,events. split;first exact Next. rewrite Clock in Ref |- *.
   exact(IMCExceptionEventHistory.IMCExceptionEventHistory.advance _ _ _ _ _ Start Ref Current).
 - split;first exact Legal. split;first exact Startup. split;last by left.
   rewrite Clock. exact Start.
Qed.
End IMCExceptionFirstRelease.
