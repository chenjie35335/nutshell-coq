From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MDUMultiplierReceiptOwner MDUMultiplierRecordedControl MDUMultiplierRequestGhost MDUMultiplierRequestValidity MDUMultiplierRequestProduct MDUMultiplierRequestLowArithmetic MDUMultiplierRequestHighArithmetic MDUMultiplierRequestWordArithmetic MDURequestOperandTransport MThreeViewLocalOperands MInstructionThreeViewFunctionFromFU MDUSharedFunction MDURequestControl WBUControlFields DUTIssueControlContract CSRResetBubbles MscratchPhaseControl EffectiveWriteIntent DUTMULResult DUTMULWResult DUTMULHighResult DUTMULFullPipelineArithmetic ReferenceMULActualArithmetic ReferenceMULWActualArithmetic ReferenceMULHActualArithmetic ReferenceMULHSUActualArithmetic ReferenceMULHUActualArithmetic.
Module MULThreeViewReceiptResult.
Module G:=MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.
Module Q:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.
Module R:=MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.
Module RL:=MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.
Module RH:=MDUMultiplierRequestHighArithmetic.MDUMultiplierRequestHighArithmetic.
Module RW:=MDUMultiplierRequestWordArithmetic.MDUMultiplierRequestWordArithmetic.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module F:=ReferenceMInstructionFields.ReferenceMInstructionFields.
Module D:=MInstructionFamilyDecode.MInstructionFamilyDecode.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module MH:=MULHighModeArithmetic.MULHighModeArithmetic.
Module H:=DUTMULHighResultFacts.DUTMULHighResultFacts.
Inductive kind:=KMUL|KMULH|KMULHSU|KMULHU|KMULW.
Definition operation op:=match op with KMUL=>D.OpMUL|KMULH=>D.OpMULH|KMULHSU=>D.OpMULHSU|KMULHU=>D.OpMULHU|KMULW=>D.OpMULW end.
Definition function op:=D.function(operation op).
Definition calculate op left right:=match op with
 |KMUL=>MUL64Arithmetic.MUL64Arithmetic.calculate left right
 |KMULH=>MH.calculate H.SignedSigned left right
 |KMULHSU=>MH.calculate H.SignedUnsigned left right
 |KMULHU=>MH.calculate H.UnsignedUnsigned left right
 |KMULW=>MULW64Arithmetic.MULW64Arithmetic.calculate left right end.
Lemma calculate_fits op left right:
 calculate op(LoCircuit.LoCircuit.fit(Fuint 64)left)(LoCircuit.LoCircuit.fit(Fuint 64)right)=calculate op left right.
Proof.
 destruct op;rewrite /calculate /MH.calculate /MULHighArithmetic.MULHighArithmetic.signed64
 /MULW64Arithmetic.MULW64Arithmetic.calculate /MUL64Arithmetic.MUL64Arithmetic.calculate
 !P.fit_uint_low !(low_low _ (leqnn 64));reflexivity.
Qed.
Lemma reference_value {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)op:
 Store.acc(F.data(operation op))(L.lane_store view)=calculate op(Store.acc 20102%num(L.lane_store view))(Store.acc 22466%num(L.lane_store view)).
Proof.
 destruct op;cbn[operation F.data calculate].
 - exact(ReferenceMULActualArithmetic.ReferenceMULActualArithmetic.actual_value view).
 - exact(ReferenceMULHActualArithmetic.ReferenceMULHActualArithmetic.actual_value view).
 - exact(ReferenceMULHSUActualArithmetic.ReferenceMULHSUActualArithmetic.actual_value view).
 - exact(ReferenceMULHUActualArithmetic.ReferenceMULHUActualArithmetic.actual_value view).
 - exact(ReferenceMULWActualArithmetic.ReferenceMULWActualArithmetic.actual_value view).
Qed.
Lemma born_current_function choices cycle states tokens stores previous inputs
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)req:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 G.born choices req ->stores(G.request_owner req)=Some(G.issue req) ->T.ex_token tokens=Some(G.request_owner req) ->
 Store.acc 41547%num(G.launch req)=Store.acc 41547%num(L.lane_store dut).
Proof.
 move=>History Born At Slot.
 destruct Born as[birth[launch_states[launch_tokens[launch_stores[launch_previous[launch_inputs[launch_view[LaunchHistory Facts]]]]]]]].
 destruct Facts as[Cycle[Launch[LaunchSlot[LaunchAt Rest]]]].
 have Current:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle states tokens stores History _(V.view_root dut)_ Slot.
 have Earlier:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices birth launch_states launch_tokens launch_stores LaunchHistory _(V.view_root launch_view)_ LaunchSlot.
 rewrite At in Current. rewrite LaunchAt in Earlier.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Current,Earlier.
 by rewrite Launch(MDUSharedFunction.MDUSharedFunction.actual_function launch_view)(MDUSharedFunction.MDUSharedFunction.actual_function dut)Current Earlier.
Qed.
Section Views.
Context choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states).
Lemma actual_request tokens stores owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 T.ex_token tokens=Some owner ->is_zero(Store.acc(F.guard(operation op))(L.lane_store reference))=false ->
 Store.acc 7879%num(L.lane_store middle)=from_nat 3 2 ->is_zero(Store.acc 41551%num(L.lane_store dut))=false.
Proof.
 move=>History Owner Active WBFU.
 have[Valid _]:=F.active_instruction reference(operation op)Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Consume:is_zero(Store.acc 8256%num(L.lane_store dut))=false.
 { case E:(is_zero(Store.acc 8256%num(L.lane_store dut)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have Flush:is_zero(Store.acc 8320%num(L.lane_store dut))=true.
 { case E:(is_zero(Store.acc 8320%num(L.lane_store dut)));first reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have Live:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.slot_live choices cycle states tokens stores previous inputs owner dut History Owner.
 have[CapturedFU _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous inputs states middle_inputs middle_states dut middle Consume.
 have Width:size(Store.acc 7967%num(L.lane_store dut))= 3 by rewrite DUTIssueControlContract.DUTIssueControlContract.observed_fu P.fit_uint_low size_low.
 have Fit:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 7967%num(L.lane_store dut))=Store.acc 7967%num(L.lane_store dut)by exact(P.fit_at_width 3 _ Width).
 rewrite Fit in CapturedFU.
 have FU:Store.acc 7967%num(L.lane_store dut)=from_nat 3 2 by rewrite -CapturedFU WBFU.
 have[FlushEq FlushWidth]:=MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width dut.
 have Zero:is_zero(Store.acc 7951%num(L.lane_store dut))=true by rewrite FlushEq Flush.
 have[flush FlushWord]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ FlushWidth.
 have Clear:Store.acc 7951%num(L.lane_store dut)=[::false].
 { destruct flush;last exact FlushWord. by rewrite FlushWord in Zero. }
 have Request:=MDURequestControl.MDURequestControl.fu2_input_valid dut true false FU Live Clear.
 by rewrite Request.
Qed.
Theorem stage3_result tokens stores pipe req op owner
 (Ghost:G.history choices cycle states tokens stores pipe):
 G.stage3 pipe=Some req ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(L.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state middle)) ->
 T.ex_token tokens=Some owner ->is_zero(Store.acc(F.guard(operation op))(L.lane_store reference))=false ->
 Store.acc 7879%num(L.lane_store middle)=from_nat 3 2 ->
 Store.acc 41693%num(L.lane_store dut)=Store.acc(F.data(operation op))(L.lane_store reference).
Proof.
 move=>Stage EvalMiddle EvalReference Previous Owner Active WBFU.
 have History:=G.projects choices cycle states tokens stores pipe Ghost.
 have Request:=actual_request tokens stores owner op History Owner Active WBFU.
 have Slot:=MDUMultiplierReceiptOwner.MDUMultiplierReceiptOwner.stage3_same_owner choices cycle states tokens stores pipe previous inputs dut req Ghost Stage Request.
 have Sources:=Q.history_sources choices cycle states tokens stores pipe Ghost.
 have Member:List.In(Some req)(G.entries pipe).
 { unfold G.entries. right;right;right;left. exact Stage. }
 have[Born At]:=Sources req Member.
 have[_[_[_ Product]]]:=R.history_data choices cycle states tokens stores pipe Ghost _(V.view_root dut).
 have Output:Store.acc 44441%num(L.lane_store dut)=LoCircuit.LoCircuit.fit(Fuint 130)(R.product req).
 { by rewrite(DUTMULFullPipelineArithmetic.DUTMULFullPipelineArithmetic.actual_mul_output dut)(Product req Stage). }
 have CurrentFunction:=MInstructionThreeViewFunctionFromFU.MInstructionThreeViewFunctionFromFU.actual_mdu_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference(operation op)(G.request_owner req)History EvalMiddle EvalReference Slot Active WBFU.
 have LaunchFunction:Store.acc 41547%num(G.launch req)=from_nat 7(function op).
 { rewrite(born_current_function choices cycle states tokens stores previous inputs dut req History Born At Slot). exact CurrentFunction. }
 have[CurrentLeft CurrentRight]:=MDURequestOperandTransport.MDURequestOperandTransport.current_operands choices cycle states tokens stores History previous inputs dut req Born Slot At.
 have[RefLeft RefRight]:=MThreeViewLocalOperands.MThreeViewLocalOperands.actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference(operation op)(G.request_owner req)History EvalMiddle EvalReference Previous Slot Active WBFU.
 have Left:LoCircuit.LoCircuit.fit(Fuint 64)(RL.left req)=Store.acc 20102%num(L.lane_store reference)by rewrite -CurrentLeft RefLeft.
 have Right:LoCircuit.LoCircuit.fit(Fuint 64)(RL.right req)=Store.acc 22466%num(L.lane_store reference)by rewrite -CurrentRight RefRight.
 have Result:Store.acc 41693%num(L.lane_store dut)=calculate op(RL.left req)(RL.right req).
 { destruct op;cbn[function operation D.function calculate]in CurrentFunction,LaunchFunction|-*.
   - rewrite(DUTMULResult.DUTMULResult.actual_result dut CurrentFunction)Output P.fit_uint_low(low_low _ (Logic.eq_refl true:64<=130)).
     exact(RL.born_product choices req Born LaunchFunction).
   - rewrite(DUTMULHighResult.DUTMULHighResult.actual_result dut H.SignedSigned CurrentFunction)Output P.fit_uint_low
     (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 130 _ Logic.eq_refl).
     exact(RH.born_product choices req H.SignedSigned Born LaunchFunction).
   - rewrite(DUTMULHighResult.DUTMULHighResult.actual_result dut H.SignedUnsigned CurrentFunction)Output P.fit_uint_low
     (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 130 _ Logic.eq_refl).
     exact(RH.born_product choices req H.SignedUnsigned Born LaunchFunction).
   - rewrite(DUTMULHighResult.DUTMULHighResult.actual_result dut H.UnsignedUnsigned CurrentFunction)Output P.fit_uint_low
     (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 130 _ Logic.eq_refl).
     exact(RH.born_product choices req H.UnsignedUnsigned Born LaunchFunction).
   - rewrite(DUTMULWResult.DUTMULWResult.actual_result dut CurrentFunction)Output /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate P.fit_uint_low(low_low _ (Logic.eq_refl true:32<=130)).
     exact(RW.born_product choices req Born LaunchFunction). }
 rewrite Result -(calculate_fits op(RL.left req)(RL.right req))Left Right.
 exact(Logic.eq_sym(reference_value reference op)).
Qed.
End Views.
Print Assumptions actual_request.
Print Assumptions stage3_result.
End MULThreeViewReceiptResult.
