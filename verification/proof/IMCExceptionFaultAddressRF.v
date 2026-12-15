From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryLoadRecordedFields DUTMemoryStoreRecordedFields ReferenceMemoryLoadLeftIndex
 ReferenceMemoryStoreLeftIndex EXMemoryCheckerIssueWord RFPhaseDirectSelectedRead EXMemoryReportExecutionAncestor.
From NutProof Require IMCExceptionFaultAddressIssue IMCExceptionReferenceFaultAddress.
Module IMCExceptionFaultAddressRF.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Import IMCExceptionFaultAddressIssue.IMCExceptionFaultAddressIssue.
Local Notation effective := IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.effective.
Import DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Local Opaque Store.acc TE.vtyp lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

Definition memory_pattern (s:Store.t):Prop :=
 let word:=Store.acc 14936%num s in
 let imm:=Store.acc 23896%num s in
 (MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.ordinary word /\ imm=normal_i word) \/
 (MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern word /\ imm=normal_s word).

Section Actual.
Context {choices k previous input st}
 (view:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous input st)
 (tok:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(ss:nat->option Store.t).
Local Notation s := (lane_store view).

(* Both instructions read rs1. The two immediate formats have different
   high fields, so transfer them separately using the actual decoded word. *)
Lemma operands_at_checker owner issue :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k st tok ss ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tok=Some owner ->
 ss owner=Some issue -> Store.acc 8337%num issue=from_nat 3 1 ->
 is_zero(Store.acc 9772%num s)=false -> Store.acc 14936%num s=low 32(Store.acc 9773%num s) ->
 memory_pattern s ->
 Store.acc 8103%num issue=[::false] /\
 Store.acc 21679%num s=Store.acc 8099%num issue /\
 Store.acc 8323%num issue=Store.acc 23896%num s.
Proof.
 move=>Origin Slot At FU Valid Decoded Pattern.
 have [actual [Recorded Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word
    choices k st tok ss _ owner Origin (view_root view) Slot.
 rewrite At in Recorded. injection Recorded as Same. subst actual.
 have Raw:Store.acc 14936%num s=low 32(Store.acc 8378%num issue).
 { by rewrite Decoded Word (low_low _ (leqnn 32)). }
 destruct Pattern as [[Load Immediate]|[Write Immediate]].
 - have IssuePattern:MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.ordinary(Store.acc 8378%num issue).
   { destruct Load as [width [Bound Match]]. exists width. split;first exact Bound.
     unfold MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern in Match|-*.
     by rewrite Raw (low_low _ (leqnn 32)) in Match. }
   have [Kind [Index Imm]]:=DUTMemoryLoadRecordedFields.DUTMemoryLoadRecordedFields.recorded_load_fields
     choices k st tok ss Origin owner issue At FU IssuePattern.
   split;first exact Kind. split.
   + rewrite (ReferenceMemoryLoadLeftIndex.ReferenceMemoryLoadLeftIndex.actual_load_left_source view Load Valid)
       Index Raw /extract. by rewrite(low_low _ (erefl true:20<=32)).
   + rewrite Imm Immediate Raw /normal_i /normal_i_payload /extract.
     by rewrite(low_low _ (leqnn 32)).
 - have IssuePattern:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 8378%num issue).
   { destruct Write as [width [Bound Match]]. exists width. split;first exact Bound.
     unfold MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern in Match|-*.
     by rewrite Raw (low_low _ (leqnn 32)) in Match. }
   have [Kind [Index Imm]]:=DUTMemoryStoreRecordedFields.DUTMemoryStoreRecordedFields.recorded_store_fields
     choices k st tok ss Origin owner issue At FU IssuePattern.
   split;first exact Kind. split.
   + rewrite (ReferenceMemoryStoreLeftIndex.ReferenceMemoryStoreLeftIndex.actual_store_left_source view Write Valid)
       Index Raw /extract. by rewrite(low_low _ (erefl true:20<=32)).
   + rewrite Imm Immediate Raw /normal_s /normal_s_payload /extract.
     by rewrite(low_low _ (erefl true:12<=32)) (low_low _ (leqnn 32)).
Qed.
End Actual.

(* The phase correspondence is the preceding induction hypothesis.
   Forwarded and zero reads use the same proof as an ordinary retirement. *)
Theorem same_sum choices initial whole (before after:point choices) events owner issue :
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
    1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after) ->
 ledger_history choices (cycle choices before)(states choices before)(tokens choices before)(stores choices before) events ->
 (is_zero (Store.acc 1297%num(lane_store(actual choices before)))=true ->
    RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(view_state(actual choices before))) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner ->
 stores choices after owner=Some issue -> Store.acc 8337%num issue=from_nat 3 1 ->
 is_zero(Store.acc 9772%num(lane_store(actual choices after)))=false ->
 Store.acc 14936%num(lane_store(actual choices after))=low 32(Store.acc 9773%num(lane_store(actual choices after))) ->
 memory_pattern (lane_store(actual choices after)) ->
 operands issue=low 39(effective (lane_store(actual choices after))).
Proof.
 move=>Link. destruct Link as [cycle older i0 s0 i1 s1 tok ss entry labels cache query output b a Exec Prefix Trace].
 move=>Eval Ledger Bank Slot At FU Valid Decoded Pattern.
 have Later:=ledger_next choices cycle older i0 s0 i1 s1 tok ss events b a Ledger Eval.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle.+1 s1 _ _ _ Later.
 have [Kind [Index Immediate]]:=operands_at_checker a _ _ owner issue Origin Slot At FU Valid Decoded Pattern.
 have [ex1 [wb1 [ex2 [wb2 [Flags _]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands
    choices cycle.+1 s1 _ _ Origin owner issue At.
 have Read:=RFPhaseDirectSelectedRead.RFPhaseDirectSelectedRead.selected_read_from_before
    choices cycle older i0 s0 i1 s1 tok ss events Ledger b a owner issue ex1 wb1 ex2 wb2 false Eval Slot At
    Flags Kind Index Bank.
 have Selected:=RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.recorded_left_selected
    choices cycle.+1 s1 _ _ Origin owner issue ex1 wb1 ex2 wb2 At Flags Kind.
 rewrite Selected ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Read.
 change(low 64(Store.acc 8326%num issue)=Store.acc 20102%num(lane_store a)) in Read.
 change(operands issue=low 39(effective (lane_store a))).
 by rewrite /operands /effective Immediate -Read (low_low _ (erefl true:39<=64)) (low_low _ (leqnn 64)).
Qed.
End IMCExceptionFaultAddressRF.
