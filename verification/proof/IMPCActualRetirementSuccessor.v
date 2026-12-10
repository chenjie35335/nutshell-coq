From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMPCReceiptCaptureSuccessor IMRedirectReceiptSuccessor.
Module IMPCActualRetirementSuccessor.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module C:=IMPCReceiptCaptureSuccessor.IMPCReceiptCaptureSuccessor.
Module Fields:=IMPCReceiptCheckerFields.IMPCReceiptCheckerFields.
Definition raw choices(current:P.point choices):bits:=Store.acc 46586%num(A.lane_store(P.actual choices current)).
Definition sequential(c:J.cell):bits:=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(J.capture_store c))(from_nat 3 4)).
Lemma clear_even word:lsb(low 39 word)=false ->false::behead(low 39 word)=low 39 word.
Proof.
 have Width:size(low 39 word)=39 by rewrite size_low.
 destruct(low 39 word)as[|bit tail];first discriminate Width.
 cbn. move=>Equal. by rewrite Equal.
Qed.
Theorem actual_cases choices initial whole current entry last origins items sources owners owner receipt c:
 G.flow choices initial whole current entry last origins items sources owners ->
 E.actual_receipt choices current owner=Some receipt ->owners owner=Some(J.capture_id c,J.capture_store c) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices current)))=J.cell_pc c ->
 (E.is_bru(E.retired_code receipt)=false /\E.is_bru(Store.acc 51300%num(J.capture_store c))=false /\low 39(E.retired_successor receipt)=sequential c) \/
 (E.is_branch(E.retired_code receipt)=true /\E.retired_successor receipt=low 39(raw choices current)) \/
 (E.is_jal(E.retired_code receipt)=true /\E.retired_successor receipt=low 39(raw choices current)) \/
 (E.is_jalr(E.retired_code receipt)=true /\E.retired_successor receipt=false::behead(low 39(raw choices current))).
Proof.
 move=>Flow Receipt Source PC.
 case Branch:(E.is_branch(E.retired_code receipt)).
 - right;left. split;first reflexivity. exact(IMRedirectReceiptSuccessor.IMRedirectReceiptSuccessor.branch_raw choices current owner receipt Receipt Branch).
 - case JAL:(E.is_jal(E.retired_code receipt)).
   + right;right;left. split;first reflexivity. exact(IMRedirectReceiptSuccessor.IMRedirectReceiptSuccessor.jal_raw choices current owner receipt Receipt JAL).
   + case JALR:(E.is_jalr(E.retired_code receipt)).
     * right;right;right. split;first reflexivity.
       have[issue[At[Owner[Cycle[Code[ReceiptPC Target]]]]]]:=E.receipt_from_owner choices current owner receipt Receipt.
       by rewrite(Fields.successor_formula choices current owner receipt Receipt)/E.normalized_successor JALR Target.
     * left. have NonBRU:E.is_bru(E.retired_code receipt)=false by rewrite/E.is_bru Branch JAL JALR.
       split;first exact NonBRU. exact(C.receipt_capture_nonbru _ _ _ _ _ _ _ _ _ _ owner receipt c Flow Receipt Source PC NonBRU).
Qed.
(* Exact local branch split for consuming a prediction. Odd JALR is explicitly
   retained as a distinct residual, never normalized by an environmental cut. *)
Theorem prediction_match_cases choices initial whole current entry last origins items sources owners owner receipt c:
 G.flow choices initial whole current entry last origins items sources owners ->
 E.actual_receipt choices current owner=Some receipt ->owners owner=Some(J.capture_id c,J.capture_store c) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices current)))=J.cell_pc c ->
 (E.is_bru(E.retired_code receipt)=false ->sequential c=J.cell_prediction c) ->
 (E.is_bru(E.retired_code receipt)=true ->low 39(raw choices current)=J.cell_prediction c) ->
 low 39(E.retired_successor receipt)=J.cell_prediction c \/
 (E.is_jalr(E.retired_code receipt)=true /\lsb(low 39(raw choices current))=true /\E.retired_successor receipt<>J.cell_prediction c).
Proof.
 move=>Flow Receipt Source PC Sequential Resolved.
 have Cases:=actual_cases _ _ _ _ _ _ _ _ _ _ owner receipt c Flow Receipt Source PC.
 destruct Cases as[[NonBRU[Capture Next]]|[[Branch Next]|[[JAL Next]|[JALR Next]]]].
 - left. by rewrite Next(Sequential NonBRU).
 - have Kind:E.is_bru(E.retired_code receipt)=true by rewrite/E.is_bru Branch.
   left. by rewrite Next(low_low _(leqnn 39))(Resolved Kind).
 - have Kind:E.is_bru(E.retired_code receipt)=true by rewrite/E.is_bru JAL orbT.
   left. by rewrite Next(low_low _(leqnn 39))(Resolved Kind).
 - have Kind:E.is_bru(E.retired_code receipt)=true by rewrite/E.is_bru JALR orbT.
   case Odd:(lsb(low 39(raw choices current))).
   + right. split;first exact JALR. split;first reflexivity.
     rewrite -(Resolved Kind). exact(IMRedirectReceiptSuccessor.IMRedirectReceiptSuccessor.jalr_odd_distinct choices current owner receipt Receipt JALR Odd).
   + left. by rewrite Next(clear_even _ Odd)(low_low _(leqnn 39))(Resolved Kind).
Qed.
End IMPCActualRetirementSuccessor.
