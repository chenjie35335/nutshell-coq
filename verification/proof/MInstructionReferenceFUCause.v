From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionCaptureFUCause MInstructionSourceFields ReferenceMInstructionThreeViews ReferenceMInstructionFields EXFunctionHistory EXFunctionJointHistory EXFunctionFUHistory EXFunctionPacketOrigin CheckerBitwiseCompletePacket WBUControlFields CSRResetBubbles.
Module MInstructionReferenceFUCause.







Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
(* Reconstruct this owner's actual capture, rather than adding a global
   no-interrupt/no-page-fault/no-access-fault execution restriction. *)
Theorem same_history_ex_fu_origin choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 exists enqueue source,
 enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num source) /\
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc 50659%num source)then from_nat 3 2 else from_nat 3 3) /\
 (Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 <->NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear source).
Proof.
 move=>History Slot Pattern.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ History owner Slot.
 have[enqueue[source[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=CheckerBitwiseCompletePacket.CheckerBitwiseCompletePacket.recorded_fields _ _ _ _ _ History owner issue At.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection _ _ _ _ _ History.
 have[Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence _ _ _ _ _ Words _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have CurrentWord:=Instructions owner Slot. rewrite(Projection owner)At in CurrentWord.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in CurrentWord.
 rewrite CurrentWord Word NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Pattern.
 apply(proj1(MInstructionSourceFields.MInstructionSourceFields.pattern_fit op _))in Pattern.
 have Saved:=Capture.
 destruct Capture as[older[source_inputs[past[origin[capture[Prefix[Same Event]]]]]]]. subst source.
 have Raw:=NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_input_fu capture op Pattern.
 have PacketFU:Store.acc 8337%num issue=
 (if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture))then from_nat 3 2 else from_nat 3 3).
 { by rewrite FU Raw. }
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu _ _ _ _ _ History _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXFU.
 rewrite PacketFU in EXFU.
 have Value:Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture))then from_nat 3 2 else from_nat 3 3).
 { rewrite EXFU. case:(is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture)));
   exact(CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.fit_nat 3 _). }
 have Cause:Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 <->NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture).
 { rewrite Value -(NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff capture).
   case:(is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture)));split;move=>Same;try reflexivity;discriminate Same. }
 exists enqueue,(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture).
 exact(conj Earlier(conj Saved(conj Pattern(conj Value Cause)))).
Qed.
(* The before-FU used by the local RF policies is the actual WBU field7879.
   Valid reference selection itself supplies the earlier actual EX consume;
   no new consume or FU premise is required in this causal characterization. *)
Theorem reference_selected_wb_fu_origin choices k older i0 s0 i1 s1 i2 s2 tokens stores
 (ex:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (wb:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 exists enqueue source,
 enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num source) /\
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)=
 (if is_zero(Store.acc 50659%num source)then from_nat 3 2 else from_nat 3 3) /\
 (Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)=from_nat 3 2 <->NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear source).
Proof.
 move=>History Slot Active.
 have Pattern:=ReferenceMInstructionThreeViews.ReferenceMInstructionThreeViews.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ ex wb reference op Active.
 have[enqueue[source[Earlier[Capture[Raw[EXFU EXCause]]]]]]:=same_history_ex_fu_origin choices k s0 tokens stores older i0 ex owner op History Slot Pattern.
 have[Valid _]:=NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction reference op Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ ex wb reference.
 have Consume:is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex))=false.
 { case E:(is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have[WBFU _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices
 (LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 ex wb Consume.
 have Fitted:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex))=Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex).
 { rewrite EXFU. case:(is_zero(Store.acc 50659%num source));
   exact(CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.fit_nat 3 _). }
 rewrite Fitted in WBFU.
 exists enqueue,source. split;first exact Earlier. split;first exact Capture. split;first exact Raw.
 split;first exact(Logic.eq_trans WBFU EXFU).
 rewrite WBFU. exact EXCause.
Qed.
Print Assumptions same_history_ex_fu_origin.
Print Assumptions reference_selected_wb_fu_origin.
End MInstructionReferenceFUCause.
