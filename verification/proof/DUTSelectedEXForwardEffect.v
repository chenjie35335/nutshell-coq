From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTSelectedEXForwardValue ALURawWriteIntent LSURawWriteIntent EffectiveWriteIntent WBUValidCycle WBUControlContract.
Module DUTSelectedEXForwardEffect.
Theorem selected_surviving_ex_effect choices owner states tokens stores older inputs next_inputs next_states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs states)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner.+1)states next_inputs next_states)
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices owner states tokens stores) right:
 EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens) ->
 Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 ~DUTLSUFaultRedirect.DUTLSUFaultRedirect.fault(ActualRegisterLane.ActualRegisterLane.lane_store before) ->
 exists writer,
 Nat.lt writer owner /\ EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some writer /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some writer /\
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 8017%num(ActualRegisterLane.ActualRegisterLane.lane_store before) /\
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(ActualRegisterLane.ActualRegisterLane.lane_store before) /\
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true].
Proof.
 move=>Present Selected NoFault.
 have [writer[Bound[EXSlot[WBSlot Data]]]]:=DUTSelectedEXForwardValue.DUTSelectedEXForwardValue.selected_surviving_forward choices owner states tokens stores older inputs next_inputs next_states before after History right Present Selected.
 have [LivePort[RawPort Source]]:=DUTForwardingSelectedWriter.DUTForwardingSelectedWriter.ex_selected_ports before right Selected.
 have [LiveAlias[RawAlias DestAlias]]:=ScoreboardProducerView.ScoreboardProducerView.ex_producer_aliases _ _ _ _ _ before.
 rewrite RawAlias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in RawPort.
 have [raw Raw]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit before 7963%num 7588%num
 ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In];tauto)
 ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields List.In];tauto).
 have RawTrue:Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true].
 { rewrite Raw in RawPort. destruct raw;first exact Raw. discriminate RawPort. }
 have Effective:Store.acc 41698%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true].
 { have [ALU|LSU]:=DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.selected_ex_fu before right Selected.
   - exact(ALURawWriteIntent.ALURawWriteIntent.alu_raw_write_enabled before ALU RawTrue).
   - exact(LSURawWriteIntent.LSURawWriteIntent.lsu_raw_write_enabled before LSU RawTrue NoFault). }
 have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices owner states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices owner states tokens stores History).
 have [Reset[Flush[Issue NewEX]]]:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.fresh_present owner _ tokens last Order Present.
 have Live:=DUTSelectedEXForwardValue.DUTSelectedEXForwardValue.selected_live before right Selected.
 have Capture:=DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb choices _ _ _ _ before Issue Live.
 have [_ FlushSame]:=PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal choices _ _ _ _ before.
 have NoFlush:is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true by rewrite -FlushSame.
 have Valid:=WBUValidCycle.WBUValidCycle.valid_two_views choices _ _ _ _ _ _ _ before after Capture Reset NoFlush.
 have [_ [Destination Enable]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices _ _ _ _ _ _ _ before after Capture.
 have Payload:Store.acc 7875%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] by rewrite Enable Effective.
 have Write:=WBUControlContract.WBUControlContract.rfwen_from_payload_and_valid after Payload Valid.
 exists writer. split;first exact Bound. split;first exact EXSlot. split;first exact WBSlot. split;first exact Data. split;last exact Write.
 rewrite Source DestAlias. exact Destination.
Qed.
Print Assumptions selected_surviving_ex_effect.
End DUTSelectedEXForwardEffect.
