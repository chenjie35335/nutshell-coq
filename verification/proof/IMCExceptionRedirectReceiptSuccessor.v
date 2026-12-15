From NutProof Require IMCExceptionOrdinaryLink IMCExceptionOrdinaryPCExpectedCursorActualStep.
From NutProof Require FrontendIMCLegalInstructionDomain.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCReceiptCheckerFields IMCPCSuccessorShapes IMCRedirectActualReceipt.
Module IMCExceptionRedirectReceiptSuccessor.
Lemma branch_raw choices before owner receipt:
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
Proof.
 move=>Receipt Kind.
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices before owner receipt Receipt.
 by rewrite(IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(IMCPCSuccessorShapes.IMCPCSuccessorShapes.branch_successor _ _ _ Kind)Target.
Qed.
Lemma jal_raw choices before owner receipt:
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
Proof.
 move=>Receipt Kind.
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices before owner receipt Receipt.
 by rewrite(IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(IMCPCSuccessorShapes.IMCPCSuccessorShapes.jal_successor _ _ _ Kind)Target.
Qed.
Lemma jalr_odd_distinct choices before owner receipt:
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->
 lsb(low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))=true ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt<>low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
Proof.
 move=>Receipt Kind Odd Equal.
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices before owner receipt Receipt.
 rewrite(IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(IMCPCSuccessorShapes.IMCPCSuccessorShapes.jalr_successor _ _ _ Kind) Target in Equal.
 rewrite -Equal in Odd. discriminate Odd.
Qed.
(* The already proved all-IMC semantic dispatch supplies reference NEXT for
   this actual redirect receipt. Owner PC and bank are simultaneous induction
   facts; raw redirect equality is never a premise. *)
Theorem actual_reference_successor choices inputs initial before after records expected last:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices before expected ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=low 39 expected ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 exists owner receipt,
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner /\IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt /\
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after expected last=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt,Some receipt) /\
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt=Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) /\
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices after(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt).
Proof.
 move=>Init Domain Past Link Eval BeforeClear AfterClear Redirect Previous OwnerPC Bank.
 have[owner[receipt[Retire[Receipt[Owner[Cycle[Target Kinds]]]]]]]:=IMCRedirectActualReceipt.IMCRedirectActualReceipt.actual_receipt choices inputs initial before records Past BeforeClear Redirect.
 have Advance:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after expected last=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt,Some receipt) by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance AfterClear Retire Receipt.
 have Match:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices after(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after expected last).1.
 { apply(IMCExceptionOrdinaryPCExpectedCursorActualStep.IMCExceptionOrdinaryPCExpectedCursorActualStep.actual_from_bank choices inputs initial before after records expected last Init Domain Past Link Eval Previous).
   - move=>other other_receipt OtherRetire OtherReceipt.
     have[issue[At[Own[Cyc[Code[PC Tar]]]]]]:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices before other other_receipt OtherReceipt.
     by rewrite PC.
   - move=>Clear. exact Bank. }
 exists owner,receipt. split;first exact Retire. split;first exact Receipt.
 split;first exact Advance. split;first exact Target. by rewrite Advance in Match.
Qed.
End IMCExceptionRedirectReceiptSuccessor.
