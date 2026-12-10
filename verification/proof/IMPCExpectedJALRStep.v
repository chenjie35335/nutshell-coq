From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCReceiptCheckerFields IMPCReceiptJumpSelection IMJALRNormalizedSavedSuccessor JALRNormalizedTargetArithmetic IMBankMemoryObservationStep ActualReferenceReset.
Module IMPCExpectedJALRStep.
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
Module Sources:=IMJALRNormalizedSavedSuccessor.IMJALRNormalizedSavedSuccessor.Sources.
Module Math:=JALRNormalizedTargetArithmetic.JALRNormalizedTargetArithmetic.
Module RV:=RFIndexedView.RFIndexedView.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module Bank:=IMBankMemoryObservationStep.IMBankMemoryObservationStep.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Lemma jalr_successor pc saved code:E.is_jalr code=true ->E.normalized_successor pc saved code=Math.clear39 saved.
Proof. move=>Kind. by rewrite/E.normalized_successor Kind. Qed.
(* Only actual rs1 low39 source-version IH is required. Normalizing the ghost
   target bit0 does not assert that the raw DUT redirect already clears it;
   odd raw redirects remain frontend/control debt, with no even-address cut. *)
Theorem actual_indexed_obligation choices inputs initial before after records expected last:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->Sources.source_relation(A.lane_store(P.actual choices after))(V.view_state(P.actual choices before))) ->
 E.jalr_obligation choices before after expected last.
Proof.
 move=>Init Domain Past Link Eval BeforeSources.
 unfold E.jalr_obligation,E.opcode_obligation.
 move=>Previous Reset owner receipt Retire Receipt Kind OwnerPC.
 have[Valid Raw]:=Fields.actual_fields choices inputs initial before after records owner receipt Past Link Eval Retire Receipt.
 have Future:=S.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have RawJALR:E.is_jalr(Store.acc 9773%num(A.lane_store(P.actual choices after)))=true.
 { by rewrite Raw /E.is_jalr /E.opcode(low_low _(erefl true:7<=32)). }
 have Active:=IMPCReceiptJumpSelection.IMPCReceiptJumpSelection.actual_selected choices inputs initial after _ false Init Domain Future Valid RawJALR.
 have[issue[At[Owner[Cycle[Code[ReceiptPC Target]]]]]]:=E.receipt_from_owner choices before owner receipt Receipt.
 have Advance:E.advance choices before after expected last=(E.retired_successor receipt,Some receipt).
 { by rewrite/E.advance Reset Retire Receipt. }
 have ResetRef:is_zero(Store.acc 8902%num(A.lane_store(P.actual choices after)))=true.
 { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(P.actual choices after)). exact Reset. }
 have Match:Math.clear39(Store.acc 46586%num(A.lane_store(P.actual choices before)))=low 39(Store.acc 9699%num(C.next_registers(V.view_state(P.actual choices after)))).
 { destruct Past as[reset_inputs first_inputs first_states view First FirstEval Prefix Trace|ex middle earlier_records Earlier First FirstEval].
   - unfold E.retire_owner in Retire.
     cbn[P.point_of P.tokens EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens T.wb_token]in Retire.
     case:(is_zero(Store.acc 7922%num(A.lane_store view)))in Retire;discriminate Retire.
   - have Result:=IMJALRNormalizedSavedSuccessor.IMJALRNormalizedSavedSuccessor.actual_same_execution choices inputs initial ex middle after earlier_records Init Domain Earlier First Link FirstEval Eval BeforeSources Active.
     rewrite ResetRef in Result. exact Result. }
 unfold E.reference_match. rewrite Advance /= (Fields.successor_formula choices before owner receipt Receipt)(jalr_successor _ _ _ Kind)Target. by rewrite Match(low_low _(leqnn 39)).
Qed.
Theorem actual_obligation choices inputs initial before after records expected last:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 E.jalr_obligation choices before after expected last.
Proof.
 move=>Init Domain Past Link Eval Previous.
 apply(actual_indexed_obligation choices inputs initial before after records expected last Init Domain Past Link Eval).
 move=>Clear. exact(RV.full_implies_view _ _ _ (Bank.indexed_from_bank _ _ (Previous Clear))).
Qed.
Print Assumptions actual_indexed_obligation.
Print Assumptions actual_obligation.
End IMPCExpectedJALRStep.
