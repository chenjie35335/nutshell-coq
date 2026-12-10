From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaSelectedCSRFields CSRRFTrackedActiveOwner CheckerCSRReferenceEffect RFPendingEffect RFPhaseCorrespondence ActualReferenceReset PipelineResetCoherence.
Module MisaRFWriteCompatibility.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module F:=MisaSelectedCSRFields.MisaSelectedCSRFields.
Module Row:=ReferenceCSRRowEffect.ReferenceCSRRowEffect.
Module DM:=DUTRFSharedMetadata.DUTRFSharedMetadata.
Module RM:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module RB:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition compatible previous_value dut_data reference_data dut_write reference_write reference_clear:Prop:=
 if reference_clear then
  if dut_write then if reference_write then dut_data=reference_data else dut_data=previous_value
  else if reference_write then previous_value=reference_data else True
 else(if dut_write then dut_data else previous_value)=zeros 64.
Lemma update_iff previous_value dut_data reference_data dw rw clear:
 ((if dw then dut_data else previous_value)=(if clear then if rw then reference_data else previous_value else zeros 64)) <->
 compatible previous_value dut_data reference_data dw rw clear.
Proof. destruct dw,rw,clear;cbn[compatible];try reflexivity. split;[move=>_;exact Logic.I|move=>_;reflexivity]. Qed.
Definition dut_selected p before:=~~is_zero(Store.acc 8029%num before)&&(Store.acc 8027%num before==from_nat 5(P.rf_index p)).
Definition reference_selected kind p after:=Row.enabled(F.code kind)after&&(P.rf_index p==to_nat(Store.acc 15936%num after)).
Definition lane_criterion kind before after p:=
 compatible(Store.acc(P.rf_register p)before)(C.fit(Fuint 64)(Store.acc 8025%num before))
 (low 64(Store.acc(Row.selected_data(F.code kind))after))
 (dut_selected p before)(reference_selected kind p after)(is_zero(Store.acc 1297%num after)).
Theorem actual_lane_iff choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)kind p d:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 S.choice_10205(A.lane_store after)=Some kind ->
 (is_zero(Store.acc 1297%num(A.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state before)) ->
 List.In p DM.lanes ->List.In d RB.lanes ->P.rf_index p=RM.lane_index(RB.lane_reference d) ->
 (Store.acc(P.rf_register p)(A.lane_store after)=Store.acc(RM.current_register(RB.lane_reference d))(C.next_registers(V.view_state after)) <->
 lane_criterion kind(A.lane_store before)(A.lane_store after)p).
Proof.
 move=>Evaluate Selected IH DMember RMember Index.
 have Class:=F.code_class kind.
 have[Pattern[Valid _]]:=F.selected_fields after kind Selected.
 have[owner Slot]:=CSRRFTrackedActiveOwner.CSRRFTrackedActiveOwner.active_checker_owner choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate Valid.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Later.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 have NoReset:is_zero(Store.acc 1297%num(A.lane_store before))=true.
 { change((if is_zero(Store.acc 7922%num(A.lane_store before))then T.wb_token tokens else None)=Some owner)in Slot.
   rewrite CheckerReset in Slot. destruct(is_zero(Store.acc 1297%num(A.lane_store before)));first reflexivity. discriminate Slot. }
 have Previous:=IH NoReset p d DMember RMember Index.
 have RLane:=lane_member d RMember.
 have Width:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_width(RB.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before RLane.
 have DWidth:size(Store.acc(P.rf_register p)(A.lane_store before))=64 by rewrite Previous Width.
 have Carry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views(RB.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after RLane.
 have Ref:=CheckerCSRReferenceEffect.CheckerCSRReferenceEffect.same_owner_reference_effect choices k.+1 s1 _ _ Origin s0 i1 after owner(F.code kind)Slot Class Pattern.
 destruct Ref as[issue[At[Earlier[Instruction Updates]]]].
 have Update:=Updates d RMember.
 unfold CheckerCSRReferenceEffect.CheckerCSRReferenceEffect.update in Update.
 rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)-Index in Update.
 have Layout:P.rf_reset p=8144%num /\P.rf_write_enable p=8029%num /\P.rf_destination p=8027%num /\P.rf_write_data p=8025%num.
 { unfold DM.lanes in DMember. apply List.in_map_iff in DMember as[iw[Same Member]]. subst p. destruct iw;repeat split;reflexivity. }
 destruct Layout as[ResetWire[EnableWire[DestinationWire DataWire]]].
 have Next:=RFPendingEffect.RFPendingEffect.actual_next p before DMember.
 unfold RFPendingEffect.RFPendingEffect.next_value in Next.
 rewrite ResetWire(ActualReferenceReset.ActualReferenceReset.physical_reset_equal before)NoReset EnableWire DestinationWire DataWire(P.fit_at_width 64 _ DWidth)in Next.
 rewrite(DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_two_views p choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after DMember)Next Update Carry -Previous.
 have Low:low 64(Store.acc(P.rf_register p)(A.lane_store before))=Store.acc(P.rf_register p)(A.lane_store before) by rewrite -DWidth low_size.
 rewrite Low.
 have Choose:
 (if is_zero(Store.acc 8029%num(A.lane_store before))then Store.acc(P.rf_register p)(A.lane_store before)
 else if Store.acc 8027%num(A.lane_store before)==from_nat 5(P.rf_index p)then C.fit(Fuint 64)(Store.acc 8025%num(A.lane_store before))else Store.acc(P.rf_register p)(A.lane_store before))=
 (if dut_selected p(A.lane_store before)then C.fit(Fuint 64)(Store.acc 8025%num(A.lane_store before))else Store.acc(P.rf_register p)(A.lane_store before)).
 { unfold dut_selected. case:(is_zero(Store.acc 8029%num(A.lane_store before)));case:(Store.acc 8027%num(A.lane_store before)==from_nat 5(P.rf_index p));reflexivity. }
 rewrite Choose. exact(update_iff _ _ _ _ _ _).
Qed.
End MisaRFWriteCompatibility.
