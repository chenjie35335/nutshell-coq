From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendDecoderOwnerLedger EXFunctionPacketOrigin.
Module FrontendOwnerLiveSources.
Module J:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=J.L. Module P:=J.P. Module A:=J.A. Module V:=J.V. Module X:=J.X.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Lemma history choices initial whole current entry last origins items sources owners:
 J.flow choices initial whole current entry last origins items sources owners ->
 X.origin_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval].
 - exact(X.origin_first choices reset_inputs initial 0 inputs states view Init Eval).
 - destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
   cbn[P.cycle P.states P.tokens P.stores P.point_of]in IH,Eval|-*.
   exact(X.origin_next choices k older i0 s0 i1 s1 tok stores v0 v1 IH Eval).
Qed.
Lemma wb_recorded choices k states tokens stores:
 X.origin_history choices k states tokens stores ->
 forall id,T.wb_token tokens=Some id ->exists issue,stores id=Some issue.
Proof.
 move=>History. destruct History as[reset_inputs initial k inputs states view Init Eval|k older i0 s0 i1 s1 tok stores v0 v1 History Eval].
 - move=>id Slot. discriminate Slot.
 - have[last[_[Bound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
   cbn[T.advance_tokens T.wb_token]. move=>id.
   case:(is_zero(Store.acc 1297%num(A.lane_store v0))&&is_zero(Store.acc 8320%num(A.lane_store v0))&& ~~is_zero(Store.acc 8256%num(A.lane_store v0)));last discriminate.
   move=>Slot. have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ History id Slot.
   exists issue. rewrite(X.record_issue_old k _ stores _ id Bound Slot). exact At.
Qed.
Lemma checker_recorded choices k states tokens stores:
 X.origin_history choices k states tokens stores ->
 forall id,T.checker_token tokens=Some id ->exists issue,stores id=Some issue.
Proof.
 move=>History. destruct History as[reset_inputs initial k inputs states view Init Eval|k older i0 s0 i1 s1 tok stores v0 v1 History Eval].
 - move=>id Slot. discriminate Slot.
 - have[last[_[_[Bound _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
   cbn[T.advance_tokens T.checker_token]. move=>id.
   case:(is_zero(Store.acc 7922%num(A.lane_store v0)));last discriminate.
   move=>Slot. have[issue At]:=wb_recorded _ _ _ _ _ History id Slot.
   exists issue. rewrite(X.record_issue_old k _ stores _ id Bound Slot). exact At.
Qed.
Theorem live_source choices initial whole current entry last origins items sources owners owner:
 J.flow choices initial whole current entry last origins items sources owners ->
 (T.ex_token(P.tokens choices current)=Some owner \/ T.wb_token(P.tokens choices current)=Some owner \/ T.checker_token(P.tokens choices current)=Some owner) ->
 exists issue id capture,P.stores choices current owner=Some issue /\ owners owner=Some(id,capture) /\
 L.W.capture_event choices id capture /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num capture) /\
 Store.acc 8140%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num capture) /\
 Store.acc 8108%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num capture).
Proof.
 move=>Flow Slot. have History:=history _ _ _ _ _ _ _ _ _ _ Flow.
 have Recorded:exists issue,P.stores choices current owner=Some issue.
 { destruct Slot as[EX|[WB|Checker]].
   - exact(EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ History owner EX).
   - exact(wb_recorded _ _ _ _ _ History owner WB).
   - exact(checker_recorded _ _ _ _ _ History owner Checker). }
 have[issue At]:=Recorded.
 have[id[capture Facts]]:=J.owner_source _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 exists issue,id,capture. exact(conj At Facts).
Qed.
Print Assumptions live_source.
End FrontendOwnerLiveSources.
