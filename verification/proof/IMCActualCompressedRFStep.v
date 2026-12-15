From NutProof Require IMCNoExceptionExecutionDomain.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCActualCArithmeticControlLinkStep IMCSelectedCompressedLoadsActualRFStep CompressedStoreOwnerRFPhaseHold IMCNoExceptionSelectedArithmeticWB ActualReferenceReset PipelineResetCoherence.
Module IMCActualCompressedRFStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Import RVCFamilyGuards.RVCFamilyGuards.
Lemma previous_reset choices initial whole before after owner:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
Proof.
 move=>Link Slot.
 have Tokens:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)by destruct Link.
 rewrite Tokens /EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token /EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Slot.
 have[_ Alias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
 rewrite Alias in Slot. case Clear:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Slot;first exact Clear. discriminate Slot.
Qed.
Theorem store_step op choices inputs initial before after records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
Proof.
 move=>Past Link Evaluate Prior Kind Selected Reset.
 have Origin:=@IMCNoExceptionSelectedArithmeticWB.IMCNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial before records Past.
 have RefReset:is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true by rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores]in Origin,Evaluate,Prior,Selected,RefReset|-*.
 exact(CompressedStoreOwnerRFPhaseHold.CompressedStoreOwnerRFPhaseHold.observed_store_phase_hold choices k older i0 s0 i1 s1 tokens stores v0 v1 op Origin Evaluate RefReset Kind Selected Prior).
Qed.
Theorem actual_step f choices inputs initial before after records events owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 IMWeakPCFrontier.IMWeakPCFrontier.weak_joint(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before) ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner ->
 List.In f FrontendIMCFamilyCoverage.FrontendIMCFamilyCoverage.families ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(ReferenceFrontendIMCActualSelection.ReferenceFrontendIMCActualSelection.reference_row f))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 (f=C_JALR ->IMWeakPCFrontier.IMWeakPCFrontier.canonical39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
Proof.
 move=>Init Along Domain Past Link Evaluate Ledger Joint Slot Member Active Canonical Reset.
 have Prior:=proj1 Joint(previous_reset choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after owner Link Slot).
 destruct f.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_ADDI4SPN. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. left;reflexivity.
 - exact(IMCSelectedCompressedLoadsActualRFStep.IMCSelectedCompressedLoadsActualRFStep.actual_joint_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW choices inputs initial before after records events Init Along Domain Past Link Evaluate Ledger(proj1 Joint)Logic.eq_refl Active Reset).
 - exact(IMCSelectedCompressedLoadsActualRFStep.IMCSelectedCompressedLoadsActualRFStep.actual_joint_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD choices inputs initial before after records events Init Along Domain Past Link Evaluate Ledger(proj1 Joint)Logic.eq_refl Active Reset).
 - exact(store_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW choices inputs initial before after records Past Link Evaluate Prior Logic.eq_refl Active Reset).
 - exact(store_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSD choices inputs initial before after records Past Link Evaluate Prior Logic.eq_refl Active Reset).
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_NOP. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_ADDI. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_ADDIW. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_LI. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_ADDI16SP. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_LUI. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_SRLI. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_SRAI. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_ANDI. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_SUB. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_XOR. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_OR. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;right;right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_AND. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;right;right;right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_SUBW. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_ADDW. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;reflexivity.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   right. exists CControlCaptureDecode.CControlCaptureDecode.O.CJ. split;first exact Active. discriminate.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   right. exists CControlCaptureDecode.CControlCaptureDecode.O.CBEQZ. split;first exact Active. discriminate.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   right. exists CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ. split;first exact Active. discriminate.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_SLLI. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;reflexivity.
 - exact(IMCSelectedCompressedLoadsActualRFStep.IMCSelectedCompressedLoadsActualRFStep.actual_joint_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP choices inputs initial before after records events Init Along Domain Past Link Evaluate Ledger(proj1 Joint)Logic.eq_refl Active Reset).
 - exact(IMCSelectedCompressedLoadsActualRFStep.IMCSelectedCompressedLoadsActualRFStep.actual_joint_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP choices inputs initial before after records events Init Along Domain Past Link Evaluate Ledger(proj1 Joint)Logic.eq_refl Active Reset).
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   right. exists CControlCaptureDecode.CControlCaptureDecode.O.CJR. split;first exact Active. discriminate.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_MV. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;reflexivity.
 - exfalso. clear -Member. cbn[FrontendIMCFamilyCoverage.FrontendIMCFamilyCoverage.families List.In]in Member. intuition discriminate.
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   right. exists CControlCaptureDecode.CControlCaptureDecode.O.CJALR. split;first exact Active. move=>_. exact(Canonical(erefl _)).
 - apply(IMCActualCArithmeticControlLinkStep.IMCActualCArithmeticControlLinkStep.actual_step choices inputs initial before after records owner Init Domain Past Link Evaluate Joint Slot);last exact Reset.
   left. exists C_ADD. split;last exact Active. unfold IMCNoExceptionAllCArithmeticJointStep.IMCNoExceptionAllCArithmeticJointStep.families. right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;reflexivity.
 - exact(store_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSWSP choices inputs initial before after records Past Link Evaluate Prior Logic.eq_refl Active Reset).
 - exact(store_step CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSDSP choices inputs initial before after records Past Link Evaluate Prior Logic.eq_refl Active Reset).
Qed.
End IMCActualCompressedRFStep.
