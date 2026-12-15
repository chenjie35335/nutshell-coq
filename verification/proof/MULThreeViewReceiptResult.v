From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MDUMultiplierReceiptOwner MDUMultiplierRecordedControl MDUMultiplierRequestGhost MDUMultiplierRequestValidity MDUMultiplierRequestProduct MDUMultiplierRequestLowArithmetic MDUMultiplierRequestHighArithmetic MDUMultiplierRequestWordArithmetic MDURequestOperandTransport MThreeViewLocalOperands MInstructionThreeViewFunctionFromFU MDUSharedFunction MDURequestControl WBUControlFields DUTIssueControlContract CSRResetBubbles MscratchPhaseControl EffectiveWriteIntent DUTMULResult DUTMULWResult DUTMULHighResult DUTMULFullPipelineArithmetic ReferenceMULActualArithmetic ReferenceMULWActualArithmetic ReferenceMULHActualArithmetic ReferenceMULHSUActualArithmetic ReferenceMULHUActualArithmetic.
Module MULThreeViewReceiptResult.














Inductive kind:=KMUL|KMULH|KMULHSU|KMULHU|KMULW.
Definition operation op:=match op with KMUL=>NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpMUL|KMULH=>NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpMULH|KMULHSU=>NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpMULHSU|KMULHU=>NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpMULHU|KMULW=>NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpMULW end.
Definition function op:=NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.function(operation op).
Definition calculate op left right:=match op with
 |KMUL=>MUL64Arithmetic.MUL64Arithmetic.calculate left right
 |KMULH=>NutProof.MULHighModeArithmetic.MULHighModeArithmetic.calculate NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedSigned left right
 |KMULHSU=>NutProof.MULHighModeArithmetic.MULHighModeArithmetic.calculate NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedUnsigned left right
 |KMULHU=>NutProof.MULHighModeArithmetic.MULHighModeArithmetic.calculate NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.UnsignedUnsigned left right
 |KMULW=>MULW64Arithmetic.MULW64Arithmetic.calculate left right end.
Lemma calculate_fits op left right:
 calculate op(LoCircuit.LoCircuit.fit(Fuint 64)left)(LoCircuit.LoCircuit.fit(Fuint 64)right)=calculate op left right.
Proof.
 destruct op;rewrite /calculate /NutProof.MULHighModeArithmetic.MULHighModeArithmetic.calculate /MULHighArithmetic.MULHighArithmetic.signed64
 /MULW64Arithmetic.MULW64Arithmetic.calculate /MUL64Arithmetic.MUL64Arithmetic.calculate
 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64));reflexivity.
Qed.
Lemma reference_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.data(operation op))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate op(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct op;cbn[operation NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.data calculate].
 - exact(ReferenceMULActualArithmetic.ReferenceMULActualArithmetic.actual_value view).
 - exact(ReferenceMULHActualArithmetic.ReferenceMULHActualArithmetic.actual_value view).
 - exact(ReferenceMULHSUActualArithmetic.ReferenceMULHSUActualArithmetic.actual_value view).
 - exact(ReferenceMULHUActualArithmetic.ReferenceMULHUActualArithmetic.actual_value view).
 - exact(ReferenceMULWActualArithmetic.ReferenceMULWActualArithmetic.actual_value view).
Qed.
Lemma born_current_function choices cycle states tokens stores previous inputs
 (dut:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)req:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req ->stores(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)=Some(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req) ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req) ->
 Store.acc 41547%num(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.launch req)=Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut).
Proof.
 move=>History Born At Slot.
 destruct Born as[birth[launch_states[launch_tokens[launch_stores[launch_previous[launch_inputs[launch_view[LaunchHistory Facts]]]]]]]].
 destruct Facts as[Cycle[Launch[LaunchSlot[LaunchAt Rest]]]].
 have Current:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle states tokens stores History _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root dut)_ Slot.
 have Earlier:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices birth launch_states launch_tokens launch_stores LaunchHistory _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root launch_view)_ LaunchSlot.
 rewrite At in Current. rewrite LaunchAt in Earlier.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Current,Earlier.
 by rewrite Launch(MDUSharedFunction.MDUSharedFunction.actual_function launch_view)(MDUSharedFunction.MDUSharedFunction.actual_function dut)Current Earlier.
Qed.
Section Views.
Context choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states
 (dut:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states).
Lemma actual_request tokens stores owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard(operation op))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 2 ->is_zero(Store.acc 41551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
Proof.
 move=>History Owner Active WBFU.
 have[Valid _]:=NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction reference(operation op)Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Consume:is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
 { case E:(is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have Flush:is_zero(Store.acc 8320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=true.
 { case E:(is_zero(Store.acc 8320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)));first reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have Live:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.slot_live choices cycle states tokens stores previous inputs owner dut History Owner.
 have[CapturedFU _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous inputs states middle_inputs middle_states dut middle Consume.
 have Width:size(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))= 3 by rewrite DUTIssueControlContract.DUTIssueControlContract.observed_fu NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Fit:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)by exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Width).
 rewrite Fit in CapturedFU.
 have FU:Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 2 by rewrite -CapturedFU WBFU.
 have[FlushEq FlushWidth]:=MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width dut.
 have Zero:is_zero(Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=true by rewrite FlushEq Flush.
 have[flush FlushWord]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ FlushWidth.
 have Clear:Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=[::false].
 { destruct flush;last exact FlushWord. by rewrite FlushWord in Zero. }
 have Request:=MDURequestControl.MDURequestControl.fu2_input_valid dut true false FU Live Clear.
 by rewrite Request.
Qed.
Theorem stage3_result tokens stores pipe req op owner
 (Ghost:NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices cycle states tokens stores pipe):
 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe=Some req ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard(operation op))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 2 ->
 Store.acc 41693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.data(operation op))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Stage EvalMiddle EvalReference Previous Owner Active WBFU.
 have History:=NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.projects choices cycle states tokens stores pipe Ghost.
 have Request:=actual_request tokens stores owner op History Owner Active WBFU.
 have Slot:=MDUMultiplierReceiptOwner.MDUMultiplierReceiptOwner.stage3_same_owner choices cycle states tokens stores pipe previous inputs dut req Ghost Stage Request.
 have Sources:=NutProof.MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_sources choices cycle states tokens stores pipe Ghost.
 have Member:List.In(Some req)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries pipe).
 { unfold NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries. right;right;right;left. exact Stage. }
 have[Born At]:=Sources req Member.
 have[_[_[_ Product]]]:=NutProof.MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.history_data choices cycle states tokens stores pipe Ghost _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root dut).
 have Output:Store.acc 44441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=LoCircuit.LoCircuit.fit(Fuint 130)(NutProof.MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.product req).
 { by rewrite(DUTMULFullPipelineArithmetic.DUTMULFullPipelineArithmetic.actual_mul_output dut)(Product req Stage). }
 have CurrentFunction:=MInstructionThreeViewFunctionFromFU.MInstructionThreeViewFunctionFromFU.actual_mdu_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference(operation op)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)History EvalMiddle EvalReference Slot Active WBFU.
 have LaunchFunction:Store.acc 41547%num(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.launch req)=from_nat 7(function op).
 { rewrite(born_current_function choices cycle states tokens stores previous inputs dut req History Born At Slot). exact CurrentFunction. }
 have[CurrentLeft CurrentRight]:=MDURequestOperandTransport.MDURequestOperandTransport.current_operands choices cycle states tokens stores History previous inputs dut req Born Slot At.
 have[RefLeft RefRight]:=MThreeViewLocalOperands.MThreeViewLocalOperands.actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference(operation op)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)History EvalMiddle EvalReference Previous Slot Active WBFU.
 have Left:LoCircuit.LoCircuit.fit(Fuint 64)(NutProof.MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.left req)=Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)by rewrite -CurrentLeft RefLeft.
 have Right:LoCircuit.LoCircuit.fit(Fuint 64)(NutProof.MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.right req)=Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)by rewrite -CurrentRight RefRight.
 have Result:Store.acc 41693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=calculate op(NutProof.MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.left req)(NutProof.MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.right req).
 { destruct op;cbn[function operation NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.function calculate]in CurrentFunction,LaunchFunction|-*.
   - rewrite(DUTMULResult.DUTMULResult.actual_result dut CurrentFunction)Output NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:64<=130)).
     exact(NutProof.MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.born_product choices req Born LaunchFunction).
   - rewrite(DUTMULHighResult.DUTMULHighResult.actual_result dut NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedSigned CurrentFunction)Output NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
     (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 130 _ Logic.eq_refl).
     exact(NutProof.MDUMultiplierRequestHighArithmetic.MDUMultiplierRequestHighArithmetic.born_product choices req NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedSigned Born LaunchFunction).
   - rewrite(DUTMULHighResult.DUTMULHighResult.actual_result dut NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedUnsigned CurrentFunction)Output NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
     (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 130 _ Logic.eq_refl).
     exact(NutProof.MDUMultiplierRequestHighArithmetic.MDUMultiplierRequestHighArithmetic.born_product choices req NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedUnsigned Born LaunchFunction).
   - rewrite(DUTMULHighResult.DUTMULHighResult.actual_result dut NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.UnsignedUnsigned CurrentFunction)Output NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
     (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 130 _ Logic.eq_refl).
     exact(NutProof.MDUMultiplierRequestHighArithmetic.MDUMultiplierRequestHighArithmetic.born_product choices req NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.UnsignedUnsigned Born LaunchFunction).
   - rewrite(DUTMULWResult.DUTMULWResult.actual_result dut CurrentFunction)Output /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:32<=130)).
     exact(NutProof.MDUMultiplierRequestWordArithmetic.MDUMultiplierRequestWordArithmetic.born_product choices req Born LaunchFunction). }
 rewrite Result -(calculate_fits op(NutProof.MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.left req)(NutProof.MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.right req))Left Right.
 exact(Logic.eq_sym(reference_value reference op)).
Qed.
End Views.
Print Assumptions actual_request.
Print Assumptions stage3_result.
End MULThreeViewReceiptResult.
