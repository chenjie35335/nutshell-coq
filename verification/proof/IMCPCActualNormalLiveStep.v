From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualRegisterLane DUTFrontendPipelineHistory EXMemoryReportExecutionAncestor FrontendDecoderOwnerLedger IMCFrontendLiveOriginConservation IMCFetchActivePendingStep IMCPCConcreteCausalLedger IMCPCExpectedCursorLedger IMCPCGeneratedCausalLedger IMCPCJointInvariantDraft LoadSynchronizedReceiptExecution MemoryQueueControlEdge.

Module IMCPCActualNormalLiveStep.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Definition origin(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c).
Definition retired_count choices(before:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=match IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before with None=>0|Some _=>1 end.
Definition logical choices(before:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(cells:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)(debts:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause):=
 drop(retired_count choices before)cells++
 if is_zero(Store.acc 47215%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))then[::]
 else[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts].
Theorem actual_projection choices initial whole before after records entry last origins items sources owners cells debts:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 2%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 map origin cells=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices before entry items sources owners ->
 map origin(logical choices before cells debts)=IMCFrontendLiveOriginConservation.IMCFrontendLiveOriginConservation.next_live choices before after entry origins sources owners.
Proof.
 move=>Run Flow Link Eval Core Top Redirect Projection.
 rewrite(IMCFrontendLiveOriginConservation.IMCFrontendLiveOriginConservation.actual_retirement_step choices initial whole before after records entry last origins items sources owners Run Flow Link Eval Core Top Redirect).
 rewrite/logical map_cat map_drop Projection/retired_count/IMCFrontendLiveOriginConservation.IMCFrontendLiveOriginConservation.fresh/IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store.
 case:(is_zero(Store.acc 47215%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));reflexivity.
Qed.
Lemma drop_member A n(xs:seq A)c:List.In c(drop n xs) ->List.In c xs.
Proof. elim:n xs=>[|n IH][|x xs] /=;try tauto. move=>Member. right. exact(IH xs Member). Qed.
Theorem actual_labels choices before cells ledger:
 (forall c,List.In c cells ->Nat.lt(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)) ->
 (forall c,List.In c cells ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes ledger(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)) ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=false ->
 is_zero(Store.acc 1343%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 47254%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 forall c,List.In c(logical choices before cells(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger)) ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)ledger)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c).
Proof.
 move=>Age Labels Clear Reset Flush c Member.
 apply List.in_app_or in Member as[Old|Fresh].
 - have InOld:=drop_member _ (retired_count choices before)cells c Old.
   have Different:Nat.eqb(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)=false.
   { apply Nat.eqb_neq. exact(Nat.lt_neq _ _(Age c InOld)). }
   rewrite(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.old_index _ _ _ _ Different). exact(Labels c InOld).
 - case Valid:(is_zero(Store.acc 47215%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)))in Fresh;first contradiction.
   destruct Fresh as[Same|Empty];last contradiction. subst c.
   cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id]. rewrite/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance Clear/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capturingb Reset Flush Valid /= Nat.eqb_refl. reflexivity.
Qed.
End IMCPCActualNormalLiveStep.
