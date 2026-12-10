From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CheckerNarrowReferenceEffect ReferenceNarrowRowEffect ReferenceNarrowLoadDataShape ReferenceNarrowLoadOperandSum DUTLoadFormatGuards DUTLoadNarrowFormatSelect LoadSelectedNarrowRecordedInstruction.
From NutProof Require Import NutCoreModel.
From NutProof Require Import ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require MisaRFWriteCompatibility CSRRFTrackedActiveOwner CheckerLDReferenceEffect ReferenceLDDataShape LoadReceiptLDOffsetPrefix ReferenceInstructionNormalization RFPendingEffect RFPhaseCorrespondence ActualReferenceReset PipelineResetCoherence.
Module LoadNarrowRFWriteCompatibility.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Math:=MisaRFWriteCompatibility.MisaRFWriteCompatibility.
Module Shape:=ReferenceLDDataShape.ReferenceLDDataShape.
Module Ref:=CheckerNarrowReferenceEffect.CheckerNarrowReferenceEffect.
Module Sel:=LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.
Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module NSD:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Module Row:=ReferenceNarrowRowEffect.ReferenceNarrowRowEffect.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module N:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module DM:=DUTRFSharedMetadata.DUTRFSharedMetadata.
Module RM:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module RB:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition dut_selected p before:=~~is_zero(Store.acc 8029%num before)&&(Store.acc 8027%num before==from_nat 5(P.rf_index p)).
Definition reference_selected(kind:K.kind) p after:=Row.ready kind after&&(P.rf_index p==to_nat(Store.acc 15936%num after)).
Definition lane_criterion(kind:K.kind) before after p:=
 Math.compatible(Store.acc(P.rf_register p)before)(C.fit(Fuint 64)(Store.acc 8025%num before))
 (low 64(N.calculate kind(Shape.read_shift(Store.acc(NSD.address kind)after)(Store.acc 24316%num after))))
 (dut_selected p before)(reference_selected kind p after)(is_zero(Store.acc 1297%num after)).
Theorem actual_lane_iff(kind:K.kind) choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)p d:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NS.guard kind)(A.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(A.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state before)) ->
 List.In p DM.lanes ->List.In d RB.lanes ->P.rf_index p=RM.lane_index(RB.lane_reference d) ->
 (Store.acc(P.rf_register p)(A.lane_store after)=Store.acc(RM.current_register(RB.lane_reference d))(C.next_registers(V.view_state after)) <->
 lane_criterion kind(A.lane_store before)(A.lane_store after)p).
Proof.
 move=>Evaluate Selected IH DMember RMember Index.
 have Valid:=Sel.checker_active kind after Selected.
 have[owner[Slot NoReset]]:=Sel.selected_owner_reset kind choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Selected.
 have Previous:=IH NoReset p d DMember RMember Index.
 have RLane:=lane_member d RMember.
 have Width:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_width(RB.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before RLane.
 have DWidth:size(Store.acc(P.rf_register p)(A.lane_store before))= 64 by rewrite Previous Width.
 have Carry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views(RB.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after RLane.
 have Update:=Ref.actual_next_lane kind after d Selected RMember.
 unfold Ref.update in Update.
 rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)Valid -Index in Update.
 have Layout:P.rf_reset p= 8144%num /\P.rf_write_enable p= 8029%num /\P.rf_destination p= 8027%num /\P.rf_write_data p= 8025%num.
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
 rewrite Choose. exact(Math.update_iff _ _ _ _ _ _).
Qed.
Print Assumptions actual_lane_iff.
End LoadNarrowRFWriteCompatibility.
