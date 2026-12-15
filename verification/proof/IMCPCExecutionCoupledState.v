From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointInvariantV2 IMCIdleOddAnchorSpan IMCRedirectCursorStep IMCPCJointSchema IMCWait2RequestAnchorSpan IMCExtraSixRequestFirstCF IMCNoExceptionActualPoint IMCIdleWaitingCursor.
From NutProof Require IMCPCConcreteCausalLedger.
From NutProof Require IMCPCGeneratedCausalLedger IMCPCGeneratedRouteSound IMCEffectiveSixWait2BirthSound.
From NutProof Require IMCPCActualCausalRoutes.
From NutProof Require IMCPCActualSuccessorLedger IMCPCReceiptCausalProvenance IMCPCReceiptLedgerLift.
Module IMCPCExecutionCoupledState.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Definition plain_cursor(claim:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_claim):Prop:=match claim with IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.OddBlocked _ _=>False|_=>True end.
Definition physical_suffix choices initial whole current(cells:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)cursor debts:Prop:=
 match cells with[::]=>True|c::rest=>IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole current)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction c)rest cursor debts end.
Record coupled choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Type:={
 ledger:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.ledger;
 generated:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole current ledger;
 joint:IMCPCJointSchema.IMCPCJointSchema.joint choices initial whole current(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole current);
 cursor_plain:plain_cursor(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ joint);
 cell_labels:forall c,List.In c(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ joint) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes ledger(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c);
 pending_labels:IMCPCJointSchema.IMCPCJointSchema.cursor_causes _ _ _ _ _ joint=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger;
 pending_realizes:forall cause,List.In cause(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger) ->exists expected,IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole current expected(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ joint))cause;
 suffix:physical_suffix choices initial whole current(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ joint)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ joint))(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger);
 successors:IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial whole current(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ joint)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ joint))(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger)
}.
Theorem empty choices initial whole current
 (state:IMCPCJointSchema.IMCPCJointSchema.joint choices initial whole current(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole current)):
 plain_cursor(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ state) ->IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole current IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.empty ->IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ state=[::] ->IMCPCJointSchema.IMCPCJointSchema.cursor_causes _ _ _ _ _ state=[::] ->
 coupled choices initial whole current.
Proof.
 move=>Plain History Cells Pending.
 refine {|ledger:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.empty;generated:=History;
 joint:=IMCPCReceiptLedgerLift.IMCPCReceiptLedgerLift.joint_lift choices initial whole current state;cursor_plain:=Plain|}.
 - move=>c Member. change(List.In c(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ state))in Member. rewrite Cells in Member. exact(False_rect _ Member).
 - change(IMCPCJointSchema.IMCPCJointSchema.cursor_causes _ _ _ _ _ state=[::]). exact Pending.
 - move=>cause Member. exact(False_rect _ Member).
 - change(physical_suffix choices initial whole current(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ state)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ state))[::]). rewrite Cells. exact I.
 - change(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial whole current(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ state)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ state))[::]). rewrite Cells. exact I.
Qed.
End IMCPCExecutionCoupledState.
