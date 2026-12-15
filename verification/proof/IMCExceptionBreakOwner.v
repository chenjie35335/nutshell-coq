From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CEBreakCaptureFunction CEBreakSystemFlag DUTIMCLegalCompressedNormalFU
 EXControlInputOrigin DUTQueueNoSecondCapture CSRFunctionHistoryJoin MscratchWDataBindings
 MscratchDataTypes CSRFixedPrivilegeReadBarrier EXOwnerUnflushedInstrValid IMRecordedCaptureOperands
 EXMemoryRequestPipelineOwner CSRSelectedImmediateHistory EXFunctionPacketOrigin.
From NutProof Require IMCExceptionBreakPriority.
Module IMCExceptionBreakOwner.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.

Theorem capture {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states):
 low 16(Store.acc 3388%num(lane_store view))=from_nat 16 36866 ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(lane_store view))=from_nat 3 3 /\
 Store.acc 3346%num(lane_store view)=from_nat 7 0 /\
 Store.acc 3348%num(lane_store view)=[::true] /\
 Store.acc 3333%num(lane_store view)=from_N 64 1.
Proof.
 move=>Break. have Guard:=DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.break_from_low16 _ Break.
 split;last exact(conj (CEBreakCaptureFunction.CEBreakCaptureFunction.actual_function_zero view Guard)
     (CEBreakCaptureValues.CEBreakCaptureValues.actual_capture0 view Guard)).
 have Pattern:=CEBreakCaptureValues.CEBreakCaptureValues.class_pattern _ Guard.
 have [_ [Base _]]:=CEBreakCaptureDecode.CEBreakCaptureDecode.base_fields view CEBreakCaptureDecode.CEBreakCaptureDecode.O.CEBREAK Pattern.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)
   (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)
   !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent fit_uint_low.
 have [_ [_ Actual]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 have [_ [_ Low]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite Actual /DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 -Low Base.
 by case:(is_zero _).
Qed.

(* The chain uses the actual instruction store at EX. The recorded issue
   operands and the live function origin are checked independently against
   the same low 16 bits. No assumption on the upper halfword is needed. *)
Theorem compressed q choices samples initial k states tokens stores entry labels cache query output previous inputs
 (view:edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples samples))true=Some initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples samples)k states tokens stores entry labels cache query output ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 7951%num(lane_store view))=true ->
 low 16(Store.acc 7678%num(lane_store view))=from_nat 16 36866 ->
 Store.acc 43311%num(lane_store view)=[::true] /\
 Store.acc 42652%num(lane_store view)=from_nat 4 3.
Proof.
 move=>Init History Slot Flush Break.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have [issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store
   _ _ _ _ _ Origin owner Slot.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores Origin.
 have [EX _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words (view_state view)(view_root view).
 have WordIssue:=EX owner Slot. rewrite (Projection owner) At in WordIssue.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in WordIssue.
 have [id [source [Reached [Recorded [Raw [_ [_ [_ [Kind Immediate]]]]]]]]]:=
   IMRecordedCaptureOperands.IMRecordedCaptureOperands.recorded_source q choices samples initial k states tokens stores entry labels cache query output owner issue
   Init History At.
 destruct Recorded as [old [input [s [org [v [Hist [Same Event]]]]]]].
 have Low:low 16(Store.acc 3388%num(lane_store v))=from_nat 16 36866.
 { rewrite WordIssue Raw Same !fit_uint_low !(low_low _ (Logic.eq_refl true:16<=64))in Break. exact Break. }
 have [_ [_ [CK CI]]]:=capture v Low.
 have IssueKind:Store.acc 8102%num issue=[::true]by rewrite Kind Same CK.
 have Address:=CSRSelectedImmediateHistory.CSRSelectedImmediateHistory.same_owner_immediate
   choices k states tokens stores previous inputs view owner issue Origin Slot At IssueKind.
 rewrite Immediate Same CI in Address.
 have [when0 [second [actual_source [Earlier [Capture [Word [Function [Observed [Unit Rest]]]]]]]]]:=
   EXControlInputOrigin.EXControlInputOrigin.actual_ex_input_origin choices k states tokens stores Origin
     (view_state view)(view_root view) owner Slot.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 destruct Capture as [old1 [input1 [s1 [org1 [v1 [Hist1 [Same1 Event1]]]]]]].
 have Low1:low 16(Store.acc 3388%num(lane_store v1))=from_nat 16 36866.
 { rewrite Word Same1 fit_uint_low (low_low _ (Logic.eq_refl true:16<=64))in Break. exact Break. }
 have [FU [Fn _]]:=capture v1 Low1. rewrite Same1 FU in Unit.
 have Alias:=lane_reference_connection view 41539%num 7966%num 7
   ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending;cbn[MscratchWDataBindings.MscratchWDataBindings.statements List.In];tauto)
   (MscratchDataTypes.MscratchDataTypes.wire_type view 41539%num(Fuint 7)ltac:(cbn[MscratchDataTypes.MscratchDataTypes.wires List.In];tauto)).
 have FN:Store.acc 41539%num(lane_store view)=from_nat 7 0 by rewrite Alias Observed Same1 Fn.
 have Valid:=EXOwnerUnflushedInstrValid.EXOwnerUnflushedInstrValid.actual_instr_valid
   choices k states tokens stores previous inputs view owner Origin Slot Flush.
 have Port:=CEBreakSystemFlag.CEBreakSystemFlag.active_unit3 view Valid Unit.
 have [Disabled _]:=CSRFixedPrivilegeReadBarrier.CSRFixedPrivilegeReadBarrier.fixed_configuration view.
 have Flag:=CEBreakSystemFlag.CEBreakSystemFlag.actual_flag view Address FN Disabled Port.
 exact(conj Flag (IMCExceptionBreakPriority.IMCExceptionBreakPriority.breakpoint view Flag)).
Qed.
End IMCExceptionBreakOwner.
