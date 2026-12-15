From NutProof Require IMCExceptionFaultOwnerValid IMCExceptionOrdinaryCEBreakCSRAddress.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CEBreakCaptureFunction CEBreakSystemFlag DUTIMCLegalCompressedNormalFU EXControlInputOrigin DUTQueueNoSecondCapture CSRFunctionHistoryJoin MscratchWDataBindings MscratchDataTypes CSRFixedPrivilegeReadBarrier CSRNoExceptionSystemFlags EXOwnerUnflushedInstrValid EXFunctionJointHistory IMCCompressedCaptureFU MInstructionSourceFields MInstructionCaptureFUCause WordAddCaptureCausality EXFunctionFUHistory.
Module IMCExceptionOrdinaryCEBreakActiveExclusion.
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
Hypothesis Domain:(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true).
Hypothesis History:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output.
Hypothesis Slot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner.
Hypothesis At:stores owner=Some issue.
Hypothesis Reset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Hypothesis Flush:is_zero(Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Theorem break_cannot_be_fu3:
 low 16(Store.acc 8378%num issue)=from_nat 16 36866 ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)<>from_nat 3 3.
Proof.
 move=>Break Unit.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Address:=IMCExceptionOrdinaryCEBreakCSRAddress.IMCExceptionOrdinaryCEBreakCSRAddress.actual_cbreak_address q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs view owner issue Init Domain History Slot At Reset Flush Break.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores Origin.
 have[EX _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have WordIssue:=EX owner Slot. rewrite(Projection owner)At in WordIssue. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in WordIssue.
 have[id[second[source[Earlier[Capture[Word[Raw[Observed Rest]]]]]]]]:=EXControlInputOrigin.EXControlInputOrigin.actual_ex_input_origin choices k states tokens stores Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 have Both:=f_equal(low 16)Word. rewrite WordIssue !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (Logic.eq_refl true:16<=64))in Both.
 have SourceBreak:low 16(Store.acc 3388%num source)=from_nat 16 36866 by rewrite -Both.
 have Guard:=DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.break_from_low16 _ SourceBreak.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 rewrite SameSource in Guard.
 have SourceFunction:=CEBreakCaptureFunction.CEBreakCaptureFunction.actual_function_zero capture Guard.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41539%num 7966%num 7
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending;cbn[MscratchWDataBindings.MscratchWDataBindings.statements List.In];tauto)
 (MscratchDataTypes.MscratchDataTypes.wire_type view 41539%num(Fuint 7)ltac:(cbn[MscratchDataTypes.MscratchDataTypes.wires List.In];tauto)).
 have Function:Store.acc 41539%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0 by rewrite Alias Observed SameSource SourceFunction.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have [_ [_ [Signal _]]]:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.control view.
 have Trap:=proj2 Domain.
 have Valid:=EXOwnerUnflushedInstrValid.EXOwnerUnflushedInstrValid.actual_instr_valid choices k states tokens stores previous edge_inputs view owner Origin Slot Flush.
 have Clear:is_zero(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Signal Valid in Trap.
   case Z:(is_zero(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   rewrite Z in Trap. discriminate Trap. }
 have[NoBreak _]:=CSRNoExceptionSystemFlags.CSRNoExceptionSystemFlags.actual_zero view Clear.
 have CSRValid:=CEBreakSystemFlag.CEBreakSystemFlag.active_unit3 view Valid Unit.
 have[Disabled _]:=CSRFixedPrivilegeReadBarrier.CSRFixedPrivilegeReadBarrier.fixed_configuration view.
 have Flag:=CEBreakSystemFlag.CEBreakSystemFlag.actual_flag view Address Function Disabled CSRValid.
 rewrite Flag in NoBreak. discriminate NoBreak.
Qed.
End Actual.
End IMCExceptionOrdinaryCEBreakActiveExclusion.
