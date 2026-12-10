From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorQuietStep IMPCExpectedNonBRUStep IMPCExpectedBranchStep IMPCExpectedJALStep IMPCExpectedJALRStep WBIssueStoreOrigin IMBankMemoryObservationStep.
Module IMPCExpectedCursorActualStep.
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
Lemma actual_receipt_present choices inputs initial before records owner:
 S.execution choices initial(Prefix.samples inputs)before records ->E.retire_owner choices before=Some owner ->
 exists receipt,E.actual_receipt choices before owner=Some receipt.
Proof.
 move=>Past Retire.
 have Origin:=@O.actual_origin choices inputs initial before records Past.
 have WB:T.wb_token(P.tokens choices before)=Some owner.
 { unfold E.retire_owner in Retire.
   case Reset:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Retire;last discriminate Retire.
   exact Retire. }
 have[issue At]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)Origin owner WB.
 unfold E.actual_receipt. rewrite At. eexists;reflexivity.
Qed.
(* Concrete finite backend dispatch. Cursor and owner-PC premises are INTERNAL
   simultaneous-induction facts from complete live CF debt, never scope.
   RF requirements occur only for a real retiring branch/JALR receipt and
   request its actual reference source lanes/views. No handler assumption,
   future policy or absence-of-debt premise is used. *)
Theorem actual_step choices inputs initial before after records expected last:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.reference_match choices before expected ->
 (forall owner receipt,E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->low 39(E.retired_pc receipt)=low 39 expected) ->
 (forall owner receipt,E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->E.is_branch(E.retired_code receipt)=true ->
  is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->BrSource.source_relation(A.lane_store(P.actual choices after))(V.view_state(P.actual choices before))) ->
 (forall owner receipt,E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->E.is_jalr(E.retired_code receipt)=true ->
  is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->JRSource.source_relation(A.lane_store(P.actual choices after))(V.view_state(P.actual choices before))) ->
 E.reference_match choices after(E.advance choices before after expected last).1.
Proof.
 move=>Init Domain Past Link Eval Previous OwnerPC BranchSources JALRSources.
 case Reset:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after))));last exact(Quiet.actual_reset choices before after expected last Reset).
 case Retire:(E.retire_owner choices before)=>[owner|];last exact(Quiet.actual_bubble choices initial(Prefix.samples inputs)before after records expected last Past Link Eval Previous Reset Retire).
 have[receipt Receipt]:=actual_receipt_present choices inputs initial before records owner Past Retire.
 have Match:=OwnerPC owner receipt Retire Receipt.
 case B:(E.is_branch(E.retired_code receipt)).
 - exact(Branch.actual_indexed_obligation choices inputs initial before after records expected last Init Domain Past Link Eval(BranchSources owner receipt Retire Receipt B)Previous Reset owner receipt Retire Receipt B Match).
 - case J:(E.is_jal(E.retired_code receipt)).
   + exact(JAL.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval Previous Reset owner receipt Retire Receipt J Match).
   + case JR:(E.is_jalr(E.retired_code receipt)).
     * exact(JALR.actual_indexed_obligation choices inputs initial before after records expected last Init Domain Past Link Eval(JALRSources owner receipt Retire Receipt JR)Previous Reset owner receipt Retire Receipt JR Match).
     * have Kind:~~E.is_bru(E.retired_code receipt)by rewrite/E.is_bru B J JR.
       exact(NonBRU.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval Previous Reset owner receipt Retire Receipt Kind Match).
Qed.
Theorem actual_from_bank choices inputs initial before after records expected last:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.reference_match choices before expected ->
 (forall owner receipt,E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->low 39(E.retired_pc receipt)=low 39 expected) ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 E.reference_match choices after(E.advance choices before after expected last).1.
Proof.
 move=>Init Domain Past Link Eval Previous OwnerPC BeforeRF.
 apply(actual_step choices inputs initial before after records expected last Init Domain Past Link Eval Previous OwnerPC).
 - move=>owner receipt Retire Receipt Kind Clear right. exact(Bank.indexed_from_bank _ _ (BeforeRF Clear)).
 - move=>owner receipt Retire Receipt Kind Clear. exact(RV.full_implies_view _ _ _ (Bank.indexed_from_bank _ _ (BeforeRF Clear))).
Qed.
Print Assumptions actual_step.
End IMPCExpectedCursorActualStep.
