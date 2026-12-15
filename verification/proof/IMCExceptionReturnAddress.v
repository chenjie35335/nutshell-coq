From NutProof Require IMCExceptionCleanOwner.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTIMCLegalNormalFU3SystemInstruction DUTEcallCaptureValues DUTBreakCaptureValues CSRSelectedImmediateHistory.
From NutProof Require IMCExceptionSystemClass IMCExceptionSystemCapture.
From NutProof Require DUTRawSourceKinds DUTDecodedInstructionSources DUTClassBitPatternTags
 DUTRVCImmediateInterpretation DUTRawDecodedImmediate CSRRegisterSourceKindWord DecoderMaskProjection.
From NutProof Require MInstructionCaptureFUCause EXFunctionFUHistory.
From NutProof Require IMCExceptionInstructionRun.
Module IMCExceptionReturnAddress.
(* The FU has already been classified. Only kind2 and the immediate
   need transport. The effective class can still be forced to zero. *)
Theorem compressed_fields{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28 (Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_N 64 1.
Proof.
 move=>Guard.
 have Selected:=IMCExceptionSystemClass.IMCExceptionSystemClass.compressed 28
   (Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))
   Logic.eq_refl Logic.eq_refl Guard.
 have Tags:DUTClassBitPatternTags.DUTClassBitPatternTags.decode false
   (Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=4
   :=IMCExceptionSystemClass.IMCExceptionSystemClass.class_selection 92 _ Selected.
 have[_ Kind]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in Kind. unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag,DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Kind. rewrite Tags in Kind.
 have K:Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { case:(is_zero _)in Kind;exact Kind. }
 split;first exact K.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 have GuardRaw:=Guard.
 have Tag:=DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.class_selects_immediate 28 _ Logic.eq_refl GuardRaw.
 have Decode:=DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.decode_interpretation(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite Tag in Decode.
 apply IMCExceptionSystemCapture.IMCExceptionSystemCapture.lookup;first exact Decode.
 unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed,DUTRawRegisterSource.DUTRawRegisterSource.instruction_word.
 rewrite CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2.
 have Low:=f_equal(low 2)(elimT eqP (proj1(elimT andP GuardRaw))).
 rewrite(low_low _ (Logic.eq_refl true:2<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Low.
 change(from_N 2 2=andB(low 2(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ones 2))in Low.
 have And:=andB1(low 2(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))). rewrite size_low in And. rewrite And in Low.
 rewrite -Low. reflexivity.
Qed.
Print Assumptions compressed_fields.
Section Actual.
Context (q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)
 (choices:LoFormalExpr.LoFormalExpr.invalid_choices)(inputs:seq(VarOrder.T*seq bits))(initial:LoCircuit.LoCircuit.circuit_state)
 (k:nat)(states:LoCircuit.LoCircuit.circuit_state)(tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(stores:nat->option Store.t)
 (entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)
 (labels:seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture))
 (cache query output:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture)
 (previous:LoCircuit.LoCircuit.circuit_state)(edge_inputs:seq(VarOrder.T*bits))
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)(owner:nat)(issue:Store.t).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Hypothesis History:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output.
Hypothesis Slot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner.
Hypothesis At:stores owner=Some issue.
Hypothesis Reset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Hypothesis Flush:is_zero(Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Hypothesis Trap:is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Lemma ex_fu_from_record:
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue).
Proof.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Current:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices k states tokens stores Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in Current. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Current. exact Current.
Qed.
Theorem actual_fu3_address:
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_N 12 0 \/Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_N 12 1.
Proof.
 move=>Unit.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[id[source[Reached[Capture[Word[FU[FrontendClear[Kind Immediate]]]]]]]]:=IMCExceptionCleanOwner.IMCExceptionCleanOwner.current_ex_capture_clear q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs view owner issue Init Domain History Slot At Reset Flush Trap.
 have IssueIM:=IMCExceptionInstructionRun.IMCExceptionInstructionRun.captured_word_imc
   choices _ initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) id source Init Domain Reached Capture.
 have CurrentFU:=ex_fu_from_record. rewrite FU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in CurrentFU.
 have InputFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num source)=from_nat 3 3 by rewrite -CurrentFU Unit.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have CIM:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))by rewrite -SameSource.
 have CFront:MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(ActualRegisterLane.ActualRegisterLane.lane_store capture)by rewrite -SameSource.
 have CFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))=from_nat 3 3 by rewrite -SameSource.
 have Instruction:=DUTIMCLegalNormalFU3SystemInstruction.DUTIMCLegalNormalFU3SystemInstruction.actual_source_system capture CIM CFront CFU.
 have Captured:Store.acc 3348%num source=[::true] /\(Store.acc 3333%num source=zeros 64 \/Store.acc 3333%num source=from_N 64 1).
 { destruct Instruction as[Call|[Break|CompressedBreak]].
   - have[_[CK CI]]:=DUTEcallCaptureValues.DUTEcallCaptureValues.actual_capture0 capture Call.
     split;first by rewrite SameSource CK. left. rewrite SameSource CI.
     case:(~~is_zero(Store.acc 49964%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))||~~is_zero(Store.acc 48372%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))||~~is_zero(Store.acc 48497%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)));reflexivity.
   - have[_[CK CI]]:=DUTBreakCaptureValues.DUTBreakCaptureValues.actual_capture0 capture Break.
     split;first by rewrite SameSource CK. rewrite SameSource CI.
     case:(~~is_zero(Store.acc 49964%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))||~~is_zero(Store.acc 48372%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))||~~is_zero(Store.acc 48497%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)));[left|right];reflexivity.
   - have[CK CI]:=compressed_fields capture CompressedBreak.
     split;first by rewrite SameSource CK. right. by rewrite SameSource CI. }
 destruct Captured as[CapturedKind CapturedWord].
 have IssueKind:Store.acc 8102%num issue=[::true]by rewrite Kind CapturedKind.
 have Address:=CSRSelectedImmediateHistory.CSRSelectedImmediateHistory.same_owner_immediate choices k states tokens stores previous edge_inputs view owner issue Origin Slot At IssueKind.
 rewrite Immediate in Address.
 destruct CapturedWord as[Zero|One].
 - left. rewrite Zero in Address. exact Address.
 - right. rewrite One in Address. exact Address.
Qed.
End Actual.
Print Assumptions ex_fu_from_record.
Print Assumptions actual_fu3_address.
End IMCExceptionReturnAddress.
