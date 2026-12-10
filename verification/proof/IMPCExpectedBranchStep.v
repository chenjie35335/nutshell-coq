From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCReceiptCheckerFields IMPCReceiptBranchSelection IMBranchResolvedSavedSuccessor IMBankMemoryObservationStep ActualReferenceReset.
Module IMPCExpectedBranchStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module Fields:=IMPCReceiptCheckerFields.IMPCReceiptCheckerFields.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module PC:=IMWeakPCFrontier.IMWeakPCFrontier.
Module Sources:=BranchThreeViewIndexedOperands.BranchThreeViewIndexedOperands.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module Bank:=IMBankMemoryObservationStep.IMBankMemoryObservationStep.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Lemma branch_successor pc saved code:E.is_branch code=true ->E.normalized_successor pc saved code=low 39 saved.
Proof.
 unfold E.is_branch,E.opcode. move/eqP=>Opcode.
 unfold E.normalized_successor,E.is_jalr,E.is_branch,E.opcode.
 by rewrite Opcode.
Qed.
(* Only actual branch source-version IH is required. The actual WB frontier
   is recovered internally from the original cursor/owner-PC ghost IH, not
   assumed as a previously completed global PC correspondence invariant. *)
Theorem actual_indexed_obligation choices inputs initial before after records expected last:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->Sources.source_relation(A.lane_store(P.actual choices after))(V.view_state(P.actual choices before))) ->
 E.branch_obligation choices before after expected last.
Proof.
 move=>Init Domain Past Link Eval BeforeSources.
 unfold E.branch_obligation,E.opcode_obligation.
 move=>Previous Reset owner receipt Retire Receipt Kind OwnerPC.
 have[Valid Raw]:=Fields.actual_fields choices inputs initial before after records owner receipt Past Link Eval Retire Receipt.
 have Future:=S.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have RawBranch:E.is_branch(Store.acc 9773%num(A.lane_store(P.actual choices after)))=true.
 { by rewrite Raw /E.is_branch /E.opcode(low_low _(erefl true:7<=32)). }
 have[n[Bound Active]]:=IMPCReceiptBranchSelection.IMPCReceiptBranchSelection.actual_selected choices inputs initial after _ Init Domain Future Valid RawBranch.
 have[issue[At[Owner[Cycle[Code[ReceiptPC Target]]]]]]:=E.receipt_from_owner choices before owner receipt Receipt.
 have Advance:E.advance choices before after expected last=(E.retired_successor receipt,Some receipt).
 { by rewrite/E.advance Reset Retire Receipt. }
 have ResetRef:is_zero(Store.acc 8902%num(A.lane_store(P.actual choices after)))=true.
 { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(P.actual choices after)). exact Reset. }
 have WB:T.wb_token(P.tokens choices before)=Some owner.
 { unfold E.retire_owner in Retire.
   case ResetWB:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Retire;last discriminate Retire.
   exact Retire. }
 have Frontier:PC.low_frontier(P.actual choices before)(P.tokens choices before).
 { move=>other Slot. rewrite WB in Slot. inversion Slot;subst other.
   rewrite -ReceiptPC. exact(Logic.eq_trans OwnerPC Previous). }
 have Match:Store.acc 46586%num(A.lane_store(P.actual choices before))=low 39(Store.acc 9699%num(C.next_registers(V.view_state(P.actual choices after)))).
 { destruct Past as[reset_inputs first_inputs first_states view First FirstEval Prefix Trace|ex middle earlier_records Earlier First FirstEval].
   - unfold E.retire_owner in Retire.
     cbn[P.point_of P.tokens EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens T.wb_token]in Retire.
     case:(is_zero(Store.acc 7922%num(A.lane_store view)))in Retire;discriminate Retire.
   - have Result:=IMBranchResolvedSavedSuccessor.IMBranchResolvedSavedSuccessor.actual_same_execution choices inputs initial ex middle after earlier_records n Init Domain Earlier First Link FirstEval Eval Bound BeforeSources Frontier Active.
     rewrite ResetRef in Result. exact Result. }
 unfold E.reference_match. rewrite Advance /= (Fields.successor_formula choices before owner receipt Receipt)(branch_successor _ _ _ Kind)Target(low_low _(leqnn 39)). by rewrite Match(low_low _(leqnn 39)).
Qed.
Theorem actual_obligation choices inputs initial before after records expected last:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 E.branch_obligation choices before after expected last.
Proof.
 move=>Init Domain Past Link Eval Previous.
 apply(actual_indexed_obligation choices inputs initial before after records expected last Init Domain Past Link Eval).
 move=>Clear right. exact(Bank.indexed_from_bank _ _ (Previous Clear)).
Qed.
Print Assumptions actual_indexed_obligation.
Print Assumptions actual_obligation.
End IMPCExpectedBranchStep.
