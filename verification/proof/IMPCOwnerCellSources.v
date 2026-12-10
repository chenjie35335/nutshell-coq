From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMPCJointInvariantDraft FrontendDecoderOwnerReached FrontendDecoderOwnerCaptureAge FrontendOwnerWBFields FrontendOwnerEXFields.
Module IMPCOwnerCellSources.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module Live:=FrontendOwnerLiveSources.FrontendOwnerLiveSources.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Definition owner_cell id capture owner(wb:bool):J.cell:=J.CFCell id capture(if wb then J.Writeback owner else J.Execute owner)[::].
Lemma live_bound choices initial whole current entry last origins items sources owners owner:
 G.flow choices initial whole current entry last origins items sources owners ->
 (T.ex_token(P.tokens choices current)=Some owner \/T.wb_token(P.tokens choices current)=Some owner) ->
 Nat.lt owner(P.cycle choices current).
Proof.
 move=>Flow Slot. have History:=Live.history _ _ _ _ _ _ _ _ _ _ Flow.
 have[seen[SeenBound[EX[WB Rest]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 destruct Slot as[Slot|Slot];[rewrite Slot in EX;exact EX|rewrite Slot in WB;exact WB].
Qed.
Lemma actual_binding choices initial whole current entry last origins items sources owners owner id capture wb:
 G.flow choices initial whole current entry last origins items sources owners ->
 owners owner=Some(id,capture) ->Nat.lt owner(P.cycle choices current) ->
 J.source_binding choices initial whole current owners(owner_cell id capture owner wb).
Proof.
 move=>Flow At Bound.
 have Reached:=FrontendDecoderOwnerReached.FrontendDecoderOwnerReached.owner_source_reached choices initial whole current entry last origins items sources owners Flow owner id capture At.
 have[Age Event]:=FrontendDecoderOwnerCaptureAge.FrontendDecoderOwnerCaptureAge.source_age choices initial whole current entry last origins items sources owners Flow owner id capture At.
 destruct Event as(older & inputs & states & entry0 & view & History & Same & Capture).
 unfold J.source_binding. cbn[owner_cell J.capture_id J.capture_store J.cell_causes].
 split;first exact Reached. split;first exact Capture.
 split.
 - apply Nat.lt_trans with owner;last exact Bound. by apply/ltP.
 - split.
   + move=>other Equal. have CellOwner:J.cell_owner(owner_cell id capture owner wb)=Some owner by destruct wb;reflexivity.
     rewrite CellOwner in Equal. injection Equal as Equal. subst other. exact At.
   + by move=>cause Member;inversion Member.
Qed.
Theorem actual_wb choices initial whole current entry last origins items sources owners owner:
 G.flow choices initial whole current entry last origins items sources owners ->T.wb_token(P.tokens choices current)=Some owner ->
 exists id capture,owners owner=Some(id,capture) /\
 J.source_binding choices initial whole current owners(owner_cell id capture owner true) /\
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices current)))=J.cell_pc(owner_cell id capture owner true).
Proof.
 move=>Flow Slot. have[id[capture[At[Event PC]]]]:=FrontendOwnerWBFields.FrontendOwnerWBFields.actual_fields choices initial whole current entry last origins items sources owners owner Flow Slot.
 exists id,capture. split;first exact At. split.
 - exact(actual_binding choices initial whole current entry last origins items sources owners owner id capture true Flow At(live_bound choices initial whole current entry last origins items sources owners owner Flow(or_intror Slot))).
 - cbn[J.cell_pc owner_cell J.capture_store]. by rewrite PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)).
Qed.
Theorem actual_ex choices initial whole current entry last origins items sources owners owner:
 G.flow choices initial whole current entry last origins items sources owners ->T.ex_token(P.tokens choices current)=Some owner ->
 exists id capture,owners owner=Some(id,capture) /\
 J.source_binding choices initial whole current owners(owner_cell id capture owner false) /\
 low 39(Store.acc 7676%num(A.lane_store(P.actual choices current)))=J.cell_pc(owner_cell id capture owner false).
Proof.
 move=>Flow Slot. have[id[capture[At[Event[PC PNPC]]]]]:=FrontendOwnerEXFields.FrontendOwnerEXFields.actual_fields choices initial whole current entry last origins items sources owners owner Flow Slot.
 exists id,capture. split;first exact At. split.
 - exact(actual_binding choices initial whole current entry last origins items sources owners owner id capture false Flow At(live_bound choices initial whole current entry last origins items sources owners owner Flow(or_introl Slot))).
 - cbn[J.cell_pc owner_cell J.capture_store]. by rewrite PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)).
Qed.
Print Assumptions actual_wb.
Print Assumptions actual_ex.
End IMPCOwnerCellSources.
