From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMCPCReceiptCaptureSuccessor IMCRedirectReceiptSuccessor.
Module IMCPCActualRetirementSuccessor.







Definition raw choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):bits:=Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Definition sequential(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):bits:=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c))(IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment(Store.acc 51300%num(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c)))).
Lemma clear_even word:lsb(low 39 word)=false ->false::behead(low 39 word)=low 39 word.
Proof.
 have Width:size(low 39 word)=39 by rewrite size_low.
 destruct(low 39 word)as[|bit tail];first discriminate Width.
 cbn. move=>Equal. by rewrite Equal.
Qed.
Theorem actual_cases choices initial whole current entry last origins items sources owners owner receipt c:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices current owner=Some receipt ->owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c) ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c ->
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=false /\IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c))=false /\low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)=sequential c) \/
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true /\IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=low 39(raw choices current)) \/
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true /\IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=low 39(raw choices current)) \/
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true /\IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=false::behead(low 39(raw choices current))).
Proof.
 move=>Flow Receipt Source PC.
 case Branch:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
 - right;left. split;first reflexivity. exact(IMCRedirectReceiptSuccessor.IMCRedirectReceiptSuccessor.branch_raw choices current owner receipt Receipt Branch).
 - case JAL:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
   + right;right;left. split;first reflexivity. exact(IMCRedirectReceiptSuccessor.IMCRedirectReceiptSuccessor.jal_raw choices current owner receipt Receipt JAL).
   + case JALR:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
     * right;right;right. split;first reflexivity.
       have[issue[At[Owner[Cycle[Code[ReceiptPC Target]]]]]]:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices current owner receipt Receipt.
       by rewrite(IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices current owner receipt Receipt)(IMCPCSuccessorShapes.IMCPCSuccessorShapes.jalr_successor _ _ _ JALR) Target.
     * left. have NonBRU:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=false by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru Branch JAL JALR.
       split;first exact NonBRU. exact(IMCPCReceiptCaptureSuccessor.IMCPCReceiptCaptureSuccessor.receipt_capture_nonbru _ _ _ _ _ _ _ _ _ _ owner receipt c Flow Receipt Source PC NonBRU).
Qed.
(* Exact local branch split for consuming a prediction. Odd JALR is explicitly
   retained as a distinct residual, never normalized by an environmental cut. *)
Theorem prediction_match_cases choices initial whole current entry last origins items sources owners owner receipt c:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices current owner=Some receipt ->owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c) ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c ->
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=false ->sequential c=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction c) ->
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->low 39(raw choices current)=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction c) ->
 low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction c \/
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true /\lsb(low 39(raw choices current))=true /\IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt<>IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction c).
Proof.
 move=>Flow Receipt Source PC Sequential Resolved.
 have Cases:=actual_cases _ _ _ _ _ _ _ _ _ _ owner receipt c Flow Receipt Source PC.
 destruct Cases as[[NonBRU[Capture Next]]|[[Branch Next]|[[JAL Next]|[JALR Next]]]].
 - left. by rewrite Next(Sequential NonBRU).
 - have Kind:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru Branch.
   left. by rewrite Next(low_low _(leqnn 39))(Resolved Kind).
 - have Kind:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru JAL orbT.
   left. by rewrite Next(low_low _(leqnn 39))(Resolved Kind).
 - have Kind:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru JALR orbT.
   case Odd:(lsb(low 39(raw choices current))).
   + right. split;first exact JALR. split;first reflexivity.
     rewrite -(Resolved Kind). exact(IMCRedirectReceiptSuccessor.IMCRedirectReceiptSuccessor.jalr_odd_distinct choices current owner receipt Receipt JALR Odd).
   + left. by rewrite Next(clear_even _ Odd)(low_low _(leqnn 39))(Resolved Kind).
Qed.
End IMCPCActualRetirementSuccessor.
