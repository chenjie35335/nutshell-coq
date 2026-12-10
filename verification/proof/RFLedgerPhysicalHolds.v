From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFLedgerPhysicalValues RFReferenceLedgerEdges.
Module RFLedgerPhysicalHolds.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem adjacent_no_write choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) newer later earlier_event earlier:
 events=newer++later::earlier_event::earlier ->
 event_owner later=None ->is_zero(Store.acc 1297%num(event_store earlier_event))=true ->
 is_zero(Store.acc 8029%num(event_store earlier_event))=true /\
 is_zero(Store.acc 8144%num(event_store earlier_event))=true.
Proof.
 move=>Events Empty Reset.
 have Edge:=RFReferenceLedgerEdges.RFReferenceLedgerEdges.adjacent_views choices k states tokens stores events History newer later earlier_event earlier Events.
 destruct Edge as[cycle[older[inputs0[states0[inputs1[states1[tokens0[stores0[before[after[Cycle0[Cycle1[Store0[Store1[Past[EarlierTokens After]]]]]]]]]]]]]]]].
 have Owner:=RFReferenceTokenLedger.RFReferenceTokenLedger.actual_token_ledger choices k states tokens stores events History newer later(earlier_event::earlier)Events.
 have Tokens:=RFReferenceTokenLedger.RFReferenceTokenLedger.ledger_tokens choices cycle.+1 states1 _ _ _ After.
 rewrite -Tokens in Owner. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]in Owner.
 have [PhysicalReset CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 rewrite Store0 in Reset. rewrite CheckerReset Reset Empty in Owner.
 have NoneWB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens0=None by symmetry;exact Owner.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle states0 tokens0 stores0 earlier Past.
 have Slots:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices cycle states0 tokens0(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices cycle states0 tokens0 stores0 Origin) _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root before).
 rewrite Store0. split;last by rewrite PhysicalReset.
 case Write:(is_zero(Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity.
 have HasWrite:RFPendingEffect.RFPendingEffect.writes(RFPendingEffect.RFPendingEffect.actual_effect before cycle tokens0)=true by unfold RFPendingEffect.RFPendingEffect.writes,RFPendingEffect.RFPendingEffect.actual_effect;cbn;rewrite Write.
 have [id SomeWB]:=RFPendingEffect.RFPendingEffect.actual_write_has_owner before cycle tokens0 Slots HasWrite.
 rewrite NoneWB in SomeWB. discriminate SomeWB.
Qed.
Theorem adjacent_physical_hold choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) newer later earlier_event earlier p old:
 events=newer++later::earlier_event::earlier ->
 event_owner later=None ->is_zero(Store.acc 1297%num(event_store earlier_event))=true ->
 List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p earlier_event old=LoCircuit.LoCircuit.fit(Fuint 64)old.
Proof.
 move=>Events Empty Reset Member.
 have [NoWrite NoReset]:=adjacent_no_write choices k states tokens stores events History newer later earlier_event earlier Events Empty Reset.
 unfold DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in Member.
 apply List.in_map_iff in Member as[iw[Same Bound]]. subst p. destruct iw.
 unfold RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect.
 by rewrite NoReset NoWrite.
Qed.
Print Assumptions adjacent_no_write.
Print Assumptions adjacent_physical_hold.
End RFLedgerPhysicalHolds.
