From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendDecoderOwnerLedger EXFunctionPacketOrigin.
Module FrontendOwnerLiveSources.

    

Lemma history choices initial whole current entry last origins items sources owners:
 NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval].
 - exact(NutProof.EXFunctionHistory.EXFunctionHistory.origin_first choices reset_inputs initial 0 inputs states view Init Eval).
 - destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
   cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]in IH,Eval|-*.
   exact(NutProof.EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tok stores v0 v1 IH Eval).
Qed.
Lemma wb_recorded choices k states tokens stores:
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some id ->exists issue,stores id=Some issue.
Proof.
 move=>History. destruct History as[reset_inputs initial k inputs states view Init Eval|k older i0 s0 i1 s1 tok stores v0 v1 History Eval].
 - move=>id Slot. discriminate Slot.
 - have[last[_[Bound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
   cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. move=>id.
   case:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))&&is_zero(Store.acc 8320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))&& ~~is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));last discriminate.
   move=>Slot. have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ History id Slot.
   exists issue. rewrite(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ id Bound Slot). exact At.
Qed.
Lemma checker_recorded choices k states tokens stores:
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some id ->exists issue,stores id=Some issue.
Proof.
 move=>History. destruct History as[reset_inputs initial k inputs states view Init Eval|k older i0 s0 i1 s1 tok stores v0 v1 History Eval].
 - move=>id Slot. discriminate Slot.
 - have[last[_[_[Bound _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
   cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]. move=>id.
   case:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));last discriminate.
   move=>Slot. have[issue At]:=wb_recorded _ _ _ _ _ History id Slot.
   exists issue. rewrite(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ id Bound Slot). exact At.
Qed.
Theorem live_source choices initial whole current entry last origins items sources owners owner:
 NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner \/ NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner \/ NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner) ->
 exists issue id capture,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue /\ owners owner=Some(id,capture) /\
 NutProof.DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id capture /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num capture) /\
 Store.acc 8140%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num capture) /\
 Store.acc 8108%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num capture).
Proof.
 move=>Flow Slot. have History:=history _ _ _ _ _ _ _ _ _ _ Flow.
 have Recorded:exists issue,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue.
 { destruct Slot as[EX|[WB|Checker]].
   - exact(EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ History owner EX).
   - exact(wb_recorded _ _ _ _ _ History owner WB).
   - exact(checker_recorded _ _ _ _ _ History owner Checker). }
 have[issue At]:=Recorded.
 have[id[capture Facts]]:=NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.owner_source _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 exists issue,id,capture. exact(conj At Facts).
Qed.
Print Assumptions live_source.
End FrontendOwnerLiveSources.
