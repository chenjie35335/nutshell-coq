From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCPCJointInvariantDraft FrontendDecoderOwnerReached FrontendDecoderOwnerCaptureAge FrontendOwnerWBFields FrontendOwnerEXFields.
Module IMCPCOwnerCellSources.
Definition owner_cell id capture owner(wb:bool):IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell:=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell id capture(if wb then IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Writeback owner else IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Execute owner)[::].
Lemma live_bound choices initial whole current entry last origins items sources owners owner:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner \/EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner) ->
 Nat.lt owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).
Proof.
 move=>Flow Slot. have History:=FrontendOwnerLiveSources.FrontendOwnerLiveSources.history _ _ _ _ _ _ _ _ _ _ Flow.
 have[seen[SeenBound[EX[WB Rest]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 destruct Slot as[Slot|Slot];[rewrite Slot in EX;exact EX|rewrite Slot in WB;exact WB].
Qed.
Lemma actual_binding choices initial whole current entry last origins items sources owners owner id capture wb:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 owners owner=Some(id,capture) ->Nat.lt owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current) ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners(owner_cell id capture owner wb).
Proof.
 move=>Flow At Bound.
 have Reached:=FrontendDecoderOwnerReached.FrontendDecoderOwnerReached.owner_source_reached choices initial whole current entry last origins items sources owners Flow owner id capture At.
 have[Age Event]:=FrontendDecoderOwnerCaptureAge.FrontendDecoderOwnerCaptureAge.source_age choices initial whole current entry last origins items sources owners Flow owner id capture At.
 destruct Event as(older & inputs & states & entry0 & view & History & Same & Capture).
 unfold IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding. cbn[owner_cell IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes].
 split;first exact Reached. split;first exact Capture.
 split.
 - apply Nat.lt_trans with owner;last exact Bound. by apply/ltP.
 - split.
   + move=>other Equal. have CellOwner:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner(owner_cell id capture owner wb)=Some owner by destruct wb;reflexivity.
     rewrite CellOwner in Equal. injection Equal as Equal. subst other. exact At.
   + by move=>cause Member;inversion Member.
Qed.
Theorem actual_wb choices initial whole current entry last origins items sources owners owner:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 exists id capture,owners owner=Some(id,capture) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners(owner_cell id capture owner true) /\
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc(owner_cell id capture owner true).
Proof.
 move=>Flow Slot. have[id[capture[At[Event PC]]]]:=FrontendOwnerWBFields.FrontendOwnerWBFields.actual_fields choices initial whole current entry last origins items sources owners owner Flow Slot.
 exists id,capture. split;first exact At. split.
 - exact(actual_binding choices initial whole current entry last origins items sources owners owner id capture true Flow At(live_bound choices initial whole current entry last origins items sources owners owner Flow(or_intror Slot))).
 - cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc owner_cell IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store]. by rewrite PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)).
Qed.
Theorem actual_ex choices initial whole current entry last origins items sources owners owner:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 exists id capture,owners owner=Some(id,capture) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners(owner_cell id capture owner false) /\
 low 39(Store.acc 7676%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc(owner_cell id capture owner false).
Proof.
 move=>Flow Slot. have[id[capture[At[Event[PC PNPC]]]]]:=FrontendOwnerEXFields.FrontendOwnerEXFields.actual_fields choices initial whole current entry last origins items sources owners owner Flow Slot.
 exists id,capture. split;first exact At. split.
 - exact(actual_binding choices initial whole current entry last origins items sources owners owner id capture false Flow At(live_bound choices initial whole current entry last origins items sources owners owner Flow(or_introl Slot))).
 - cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc owner_cell IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store]. by rewrite PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)).
Qed.
End IMCPCOwnerCellSources.
