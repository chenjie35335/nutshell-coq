From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMRedirectActualReceipt.
Module IMRedirectReceiptSuccessor.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module Fields:=IMPCReceiptCheckerFields.IMPCReceiptCheckerFields.
Lemma branch_raw choices before owner receipt:
 E.actual_receipt choices before owner=Some receipt ->E.is_branch(E.retired_code receipt)=true ->
 E.retired_successor receipt=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))).
Proof.
 move=>Receipt Kind.
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=E.receipt_from_owner choices before owner receipt Receipt.
 by rewrite(Fields.successor_formula choices before owner receipt Receipt)(IMPCExpectedBranchStep.IMPCExpectedBranchStep.branch_successor _ _ _ Kind)Target.
Qed.
Lemma jal_raw choices before owner receipt:
 E.actual_receipt choices before owner=Some receipt ->E.is_jal(E.retired_code receipt)=true ->
 E.retired_successor receipt=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))).
Proof.
 move=>Receipt Kind.
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=E.receipt_from_owner choices before owner receipt Receipt.
 by rewrite(Fields.successor_formula choices before owner receipt Receipt)(IMPCExpectedJALStep.IMPCExpectedJALStep.jal_successor _ _ _ Kind)Target.
Qed.
Lemma jalr_odd_distinct choices before owner receipt:
 E.actual_receipt choices before owner=Some receipt ->E.is_jalr(E.retired_code receipt)=true ->
 lsb(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))))=true ->
 E.retired_successor receipt<>low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))).
Proof.
 move=>Receipt Kind Odd Equal.
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=E.receipt_from_owner choices before owner receipt Receipt.
 rewrite(Fields.successor_formula choices before owner receipt Receipt)/E.normalized_successor Kind Target in Equal.
 rewrite -Equal in Odd. discriminate Odd.
Qed.
(* The already proved all-IM semantic dispatch supplies reference NEXT for
   this actual redirect receipt. Owner PC and bank are simultaneous induction
   facts; raw redirect equality is never a premise. *)
Theorem actual_reference_successor choices inputs initial before after records expected last:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 E.reference_match choices before expected ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices before)))=low 39 expected ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state(P.actual choices before)) ->
 exists owner receipt,
 E.retire_owner choices before=Some owner /\E.actual_receipt choices before owner=Some receipt /\
 E.advance choices before after expected last=(E.retired_successor receipt,Some receipt) /\
 E.retired_saved_target receipt=Store.acc 46586%num(A.lane_store(P.actual choices before)) /\
 E.reference_match choices after(E.retired_successor receipt).
Proof.
 move=>Init Domain Past Link Eval BeforeClear AfterClear Redirect Previous OwnerPC Bank.
 have[owner[receipt[Retire[Receipt[Owner[Cycle[Target Kinds]]]]]]]:=IMRedirectActualReceipt.IMRedirectActualReceipt.actual_receipt choices inputs initial before records Past BeforeClear Redirect.
 have Advance:E.advance choices before after expected last=(E.retired_successor receipt,Some receipt) by rewrite/E.advance AfterClear Retire Receipt.
 have Match:E.reference_match choices after(E.advance choices before after expected last).1.
 { apply(IMPCExpectedCursorActualStep.IMPCExpectedCursorActualStep.actual_from_bank choices inputs initial before after records expected last Init Domain Past Link Eval Previous).
   - move=>other other_receipt OtherRetire OtherReceipt.
     have[issue[At[Own[Cyc[Code[PC Tar]]]]]]:=E.receipt_from_owner choices before other other_receipt OtherReceipt.
     by rewrite PC.
   - move=>Clear. exact Bank. }
 exists owner,receipt. split;first exact Retire. split;first exact Receipt.
 split;first exact Advance. split;first exact Target. by rewrite Advance in Match.
Qed.
End IMRedirectReceiptSuccessor.
