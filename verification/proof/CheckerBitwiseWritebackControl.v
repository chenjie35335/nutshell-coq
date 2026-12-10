From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerBitwiseControlPacket CheckerBitwiseWritebackDestination ALURawWriteIntent EXWriteEnableHistory EXTokenHistoryValidity EffectiveWriteIntent EffectiveWriteIntentBindings.
Module CheckerBitwiseWritebackControl.
Theorem same_owner_wb_control choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store cycle older i0 s0 i1 s1 slots origin
 (ex_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (wb_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1),
 stores owner=Some issue_store /\ enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 k=cycle.+2 /\ EXFunctionHistory.EXFunctionHistory.origin_history choices cycle s0 slots origin /\ origin owner=Some issue_store /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)(EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)origin) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)=Some owner /\
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=(if is_zero(Store.acc 50659%num source_store)then extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))else zeros 5) /\
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=[::is_zero(Store.acc 50659%num source_store)].
Proof.
 move=> Slot Ordinary Active.
 have [issue_store[enqueue[source_store[At[Earlier[Capture[Instruction[RD[WEN FU]]]]]]]]]:=CheckerBitwiseControlPacket.CheckerBitwiseControlPacket.same_owner_destination choices k states tokens stores History view owner f Slot Ordinary Active.
 have [cycle[older[i0[s0[i1[s1[slots[origin[ex_view[wb_view[Cycle[Past[EXSlot[Preserve[WBHistory[WBSlot Data]]]]]]]]]]]]]]]]:=CheckerPastALUWriteback.CheckerPastALUWriteback.checker_alu_writeback choices k states tokens stores History owner Slot.
 have PastAt:origin owner=Some issue_store by rewrite -Preserve.
 have EXRD:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination choices cycle s0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXRD. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXRD.
 have CaptureActive:=CheckerBitwiseWritebackDestination.CheckerBitwiseWritebackDestination.wb_capture_active _ _ _ _ WBSlot.
 have [_[WBTarget WBEnable]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 ex_view wb_view CaptureActive.
 rewrite EXRD ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent RD CheckerBitwiseDestination.CheckerBitwiseDestination.fit_destination in WBTarget.
 have EXWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices cycle s0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle s0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXWEN,EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXWEN,EXFU.
 rewrite WEN CheckerBitwiseDestination.CheckerBitwiseDestination.fit_bit in EXWEN.
 rewrite FU CheckerBitwiseControlPacket.CheckerBitwiseControlPacket.fit_fu in EXFU.
 have Slots:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices cycle.+1 s1 _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ WBHistory)(ActualFlatEdgeView.ActualFlatEdgeView.view_state wb_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root wb_view).
 destruct Slots as[_[Valid _]]. rewrite WBSlot in Valid. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied]in Valid.
 have WBValid:Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=[::true] by rewrite(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_boolean wb_view) -Valid.
 have Write:Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=[::is_zero(Store.acc 50659%num source_store)].
 { have Qualified:=EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write wb_view. rewrite WBValid in Qualified.
   case Clear:(is_zero(Store.acc 50659%num source_store)).
   - have Raw:Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=[::true] by rewrite EXWEN Clear.
     have ALU:Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 0 by rewrite EXFU Clear.
     have Effective:=ALURawWriteIntent.ALURawWriteIntent.alu_raw_write_enabled ex_view ALU Raw.
     have WBWrite:Store.acc 7875%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=[::true] by rewrite WBEnable Effective.
     by rewrite Qualified WBWrite.
   - have Raw:Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=[::false] by rewrite EXWEN Clear.
     have[bit Effective]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit ex_view 41698%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41785%num)(@Eref VarOrder.T 41784%num))ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In];tauto)ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.target_type;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.targets List.In];tauto).
     have Suppressed:Store.acc 41698%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=[::false].
     { destruct bit;last exact Effective.
       have Impossible:=EffectiveWriteIntent.EffectiveWriteIntent.ex_effective_implies_raw ex_view Effective. rewrite Raw in Impossible. discriminate Impossible. }
     have WBWrite:Store.acc 7875%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=[::false] by rewrite WBEnable Suppressed.
     by rewrite Qualified WBWrite. }
 exists issue_store,enqueue,source_store,cycle,older,i0,s0,i1,s1,slots,origin,ex_view,wb_view.
 exact(conj At(conj Earlier(conj Capture(conj Cycle(conj Past(conj PastAt(conj WBHistory(conj WBSlot(conj WBTarget Write))))))))).
Qed.
Print Assumptions same_owner_wb_control.
End CheckerBitwiseWritebackControl.
