From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaReferenceImmediateNone MisaWriteAddress MisaReferenceOwnerLedger MisaJointEffectHistory MisaPhysicalTimeline MisaWriteOwner CSRFunctionHistoryJoin CSRCheckerRawPatternTransport CSRCapturedFunctionCause MisaActiveImmediateFunction CSRReferenceDestination CSRReadCheckerAddressTransport CSRReferenceAddressFields CSRReferenceSourceIndex CSRResetBubbles MisaWriteConsume WBUInstructionContract GeneralCommitObservation MscratchInstructionFields MscratchWDataImmediate CSRProofSupportMscratchEncodedZero DUTMisaReadRouteValues MisaActualWrite MscratchWDataMath MscratchWDataReferenceMath MscratchReadMath MisaReferenceActualChoice MisaReferenceClockEffects ParameterizedRFTransitionCone.
Module MisaImmediateNoneNeutral.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Q:=MisaReferenceOwnerLedger.MisaReferenceOwnerLedger.
Module H:=MisaJointEffectHistory.MisaJointEffectHistory.
Module T:=MisaPhysicalTimeline.MisaPhysicalTimeline.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem actual_none_neutral choices k older i0 s0 i1 s1 i2 s2 tokens origin dut_events ref_events
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)op:
 Q.history choices k s0 tokens origin dut_events ref_events ->
 is_zero(Store.acc 43903%num(A.lane_store dut))=false ->
 List.In op[::6;7] ->D.pattern op(Store.acc 14936%num(A.lane_store reference)) ->
 (S.choice_10205(A.lane_store reference)=None <->is_zero(Store.acc 21679%num(A.lane_store reference))=true) /\
 (S.choice_10205(A.lane_store reference)=None ->
 Store.acc 41911%num(C.next_registers(V.view_state dut))=C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store dut)) /\
 Store.acc 9848%num(A.lane_store reference)=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store reference))).
Proof.
 move=>History Write Immediate Pattern.
 have Class:List.In op D.operations.
 { destruct Immediate as[Same|[Same|Impossible]];try contradiction;subst op;cbn[D.operations List.In];tauto. }
 have Joint:=Q.projects_dut choices k s0 tokens origin dut_events ref_events History.
 have[state[Root Validity]]:=T.history_slot_validity choices k s0 tokens origin dut_events Joint.
 rewrite(V.view_root dut)in Root. have Same:=Some_inj Root. subst state.
 have[owner Slot]:=MisaWriteOwner.MisaWriteOwner.actual_write_has_ex_owner dut tokens Validity Write.
 have[common[Common Keys]]:=H.projects_common choices k s0 tokens origin dut_events Joint.
 have[stores Functions]:=CSRFunctionHistoryJoin.CSRFunctionHistoryJoin.csr_has_function_history choices k s0 tokens origin common Common.
 have RawPattern:=CSRCheckerRawPatternTransport.CSRCheckerRawPatternTransport.actual_ex_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference op Class Pattern.
 have[enqueue[source[Earlier[Capture[Raw[Function Cause]]]]]]:=CSRCapturedFunctionCause.CSRCapturedFunctionCause.same_owner_function_cause choices k s0 tokens stores older i0 dut owner op Functions Slot Class RawPattern.
 have Operation:Store.acc 41539%num(A.lane_store dut)=from_nat 7 op.
 { case Clear:(is_zero(Store.acc 50659%num source))in Function;first exact Function.
   have Disabled:=MisaActiveImmediateFunction.MisaActiveImmediateFunction.default_function_disables_misa_write dut Function.
   rewrite Disabled in Write. discriminate Write. }
 have DutAddress:=MisaWriteAddress.MisaWriteAddress.actual_address dut Write.
 have AddressTransport:=CSRReadCheckerAddressTransport.CSRReadCheckerAddressTransport.same_owner_reference_address choices k older i0 s0 i1 s1 i2 s2 tokens stores dut middle reference owner op Functions Slot Class Pattern Operation.
 have RefAddress:=CSRReferenceAddressFields.CSRReferenceAddressFields.actual_address reference op Class Pattern.
 have Address:Store.acc 15513%num(A.lane_store reference)=from_nat 12 769 by rewrite RefAddress -AddressTransport DutAddress.
 have Choice:=MisaReferenceImmediateNone.MisaReferenceImmediateNone.none_iff_zero reference op Immediate Pattern Address.
 split;first exact Choice. move=>NoneChoice. have Zero:=proj1 Choice NoneChoice.
 have Held:Store.acc 9848%num(A.lane_store reference)=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store reference)).
 { rewrite(S.actual_output_payload reference)NoneChoice.
   change(C.fit(Fuint 64)(Store.acc 14662%num(A.lane_store reference))=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store reference))).
   by rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_old reference)P.fit_idempotent. }
 have[Valid[Unblocked Decode]]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction reference op Class Pattern.
 have Formula:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Reset:is_zero(Store.acc 41544%num(A.lane_store dut))=true.
 { case Gate:(is_zero(Store.acc 41544%num(A.lane_store dut)));first reflexivity.
   rewrite Formula Gate /= ?andbF in Valid. discriminate Valid. }
 have Consume:=MisaWriteConsume.MisaWriteConsume.actual_write_consumes dut Write.
 have WB:=WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices _ _ _ _ _ _ _ dut middle Consume.
 have CheckRaw:=GeneralCommitObservation.reference_instruction_two_views_general choices _ _ _ _ _ _ _ middle reference.
 rewrite WB in CheckRaw.
 have Transport:Store.acc 9773%num(A.lane_store reference)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 7678%num(A.lane_store dut)).
 { unfold MscratchInstructionFields.MscratchInstructionFields.checker_expression. rewrite !P.fit_idempotent in CheckRaw|-*. exact CheckRaw. }
 have Index:=CSRReferenceSourceIndex.CSRReferenceSourceIndex.actual_csr_index reference op Class Pattern.
 rewrite Valid Decode Transport(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 19 15(erefl true))in Index.
 have Operand:Store.acc 44069%num(A.lane_store dut)=zext 59(Store.acc 21679%num(A.lane_store reference)).
 { rewrite Index(MscratchWDataImmediate.MscratchWDataImmediate.actual_zimm dut)(CSRProofSupportMscratchEncodedZero.CSRProofSupportMscratchEncodedZero.actual_instruction_zimm_field dut).
   by rewrite P.fit_uint_low /extract(low_low _ (erefl true:20<=64)). }
 have ZimmZero:Store.acc 21679%num(A.lane_store reference)=zeros 5.
 { by rewrite(is_zero_zeros Zero)(MscratchWDataReferenceMath.MscratchWDataReferenceMath.width_21679 reference). }
 rewrite ZimmZero in Operand.
 change(Store.acc 44069%num(A.lane_store dut)=zeros 64)in Operand.
 have Read:=DUTMisaReadRouteValues.DUTMisaReadRouteValues.value_42046 dut DutAddress.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store dut))) = 64 by rewrite P.fit_uint_low size_low.
 split;last exact Held. rewrite(MisaActualWrite.MisaActualWrite.actual_update dut Reset)Write.
 destruct Immediate as[Same|[Same|Impossible]];try contradiction;subst op.
 - rewrite(MscratchWDataMath.MscratchWDataMath.csrrsi dut Operation)Read Operand.
   by rewrite(MscratchWDataMath.MscratchWDataMath.or_zero_right _ Width)P.fit_idempotent.
 - rewrite(MscratchWDataMath.MscratchWDataMath.csrrci dut Operation)Read Operand invB_zeros.
   by rewrite MscratchReadMath.MscratchReadMath.fit_and_ones P.fit_idempotent.
Qed.
Print Assumptions actual_none_neutral.
End MisaImmediateNoneNeutral.
