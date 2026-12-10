From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXFunctionFUJointHistory DUTQueueControlOriginIssue DUTQueueControlCaptureInput EXDestinationHistory EXWriteEnableHistory.
Module EXControlInputOrigin.
Theorem actual_ex_input_origin choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall state, LoCircuit.LoCircuit.state_at [::] states=Some state ->
 forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 exists enqueue second source_store,
 enqueue < id /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue second source_store /\
 Store.acc (7678%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (if second then (2999%num) else (3388%num)) source_store) /\
 Store.acc (7594%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (if second then (2915%num) else (3346%num)) source_store) /\
 Store.acc (7966%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (if second then (2915%num) else (3346%num)) source_store) /\
 Store.acc (7967%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (if second then (2917%num) else (3347%num)) source_store) /\
 Store.acc (7962%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (if second then (2907%num) else (3342%num)) source_store) /\
 Store.acc (7963%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (if second then (2909%num) else (3343%num)) source_store).
Proof.
 intros History state Root id Slot.
 have [store At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store
 choices k states tokens stores History id Slot.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources
 choices k states tokens stores History.
 have [older [inputs [past [pastorigins [view [Past [Same Capture]]]]]]]:=Witness id store At.
 have [position [Bound [Index [Word [Function InputFU]]]]]:=
 DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu
 choices id older inputs past pastorigins view Past.
 have [enqueue [second [source_store [Source [Earlier [Event Control]]]]]]:=
 DUTQueueControlOriginIssue.DUTQueueControlOriginIssue.issue_control_capture
 choices id older inputs past pastorigins view Past ltac:(by rewrite -Same).
 have Tail:to_nat(Store.acc (312%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=position.
 { rewrite Index. exact(@to_nat_from_nat_bounded 2 position Bound). }
 rewrite Tail in Source. rewrite Source in Word Function InputFU.
 have ControlRD:=Control 0 (erefl true).
 have ControlWEN:=Control 1 (erefl true).
 have InputRD:=DUTQueueControlCaptureInput.DUTQueueControlCaptureInput.actual_capture_input view 0
 ltac:(cbn [DUTQueueControlSelectionBindings.DUTQueueControlSelectionBindings.fields iota List.In];tauto).
 have InputWEN:=DUTQueueControlCaptureInput.DUTQueueControlCaptureInput.actual_capture_input view 1
 ltac:(cbn [DUTQueueControlSelectionBindings.DUTQueueControlSelectionBindings.fields iota List.In];tauto).
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection
 choices k states tokens stores History.
 have [Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence
 choices k states tokens words Words state Root.
 have Instruction:=Instructions id Slot.
 have [Raw Observed]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions
 choices k states tokens stores History state Root id Slot.
 have CurrentFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu
 choices k states tokens stores History state Root id Slot.
 have CurrentRD:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination
 choices k states tokens stores History state Root id Slot.
 have CurrentWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable
 choices k states tokens stores History state Root id Slot.
 rewrite (Projection id) At in Instruction.
 rewrite At in Raw Observed CurrentFU CurrentRD CurrentWEN.
 cbn [EXFunctionHistory.EXFunctionHistory.field_value] in Instruction, Raw, Observed, CurrentFU, CurrentRD, CurrentWEN.
 rewrite Same in Instruction Raw Observed CurrentFU CurrentRD CurrentWEN.
 exists enqueue,second,source_store. split; first exact Earlier. split; first exact Event.
 rewrite Instruction Raw Observed CurrentFU CurrentRD CurrentWEN Word Function InputFU InputRD InputWEN ControlRD ControlWEN.
 cbn [DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value
 DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.width
 DUTQueuePacketWrite.DUTQueuePacketWrite.input0_field DUTQueuePacketWrite.DUTQueuePacketWrite.input1_field
 DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value DUTQueueFUOrigin.DUTQueueFUOrigin.field_value
 DUTQueueControlCaptureInput.DUTQueueControlCaptureInput.capture
 DUTQueueControlIssueBindings.DUTQueueControlIssueBindings.issue
 DUTQueueControlSelectionBindings.DUTQueueControlSelectionBindings.width
 DUTQueueControlWrite.DUTQueueControlWrite.input0_field DUTQueueControlWrite.DUTQueueControlWrite.input1_field].
 repeat rewrite ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 repeat split; reflexivity.
Qed.
Print Assumptions actual_ex_input_origin.
End EXControlInputOrigin.
