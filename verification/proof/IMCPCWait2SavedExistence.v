From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMCPCWait2SavedInverse IBFRedirectStateCancellation RFInitializationBase.
Module IMCPCWait2SavedExistence.














Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma reset_next_idle{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 51294%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0.
Proof.
 move=>Cache.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46571%num 1343%num 1
 ltac:(apply IMCCaptureControlFacts.IMCCaptureControlFacts.reset_pending;cbn[IMCCaptureControlFacts.IMCCaptureControlFacts.reset_statements List.In];tauto)
 ltac:(apply IBF101ProtocolBindings.IBF101ProtocolBindings.field_type;cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto).
 have[reset ResetWord]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 1343%num 2%num
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.statement_pending;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.statements List.In];tauto)
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 have Reset:is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite(FetchResetAliases.FetchResetAliases.cache_reset_equal view)-(FetchResetAliases.FetchResetAliases.shared_reset view)ResetWord in Cache.
   rewrite Alias ResetWord. destruct reset;[reflexivity|discriminate Cache]. }
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 unfold DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.actual_type view 51293%num(Fuint 2)ltac:(cbn[IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.fields List.In];tauto))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset in Value.
 change(Some(from_nat 2 0)=Some word)in Value. injection Value as Same. rewrite -Same in Next. exact Next.
Qed.
Lemma waiting_uncanceled choices initial whole before after:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after)=from_nat 2 2 ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=false.
Proof.
 move=>Link Waiting. have Next:=IMCPCWait2SavedInverse.IMCPCWait2SavedInverse.point_next_state _ _ _ _ _ Link Waiting.
 case Flag:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before));last reflexivity.
 have[Reset|Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_true _ Flag.
 - have Idle:=reset_next_idle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Reset. rewrite Next in Idle. discriminate Idle.
 - have Idle:=IBFRedirectStateCancellation.IBFRedirectStateCancellation.redirect_next_idle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Redirect.
   rewrite Next in Idle. discriminate Idle.
Qed.
Lemma cycle_zero_idle choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current=0 ->
 Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current)=from_nat 2 0.
Proof.
 move=>Execution. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past Link Eval];move=>ZeroCycle.
 - have[root[Root[_ Zero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix Logic.eq_refl DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame Init.
   change(Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0).
   rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix root Root DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame)Zero. reflexivity.
 - destruct Link. discriminate ZeroCycle.
Qed.
Theorem actual_saved_exists choices initial whole current ledger:
 IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole current ledger ->
 Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current)=from_nat 2 2 ->
 exists id store,IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger=Some(id,store).
Proof.
 move=>History. induction History as[current records Run Zero|before after old records History IH Run Link Eval];move=>Waiting.
 - have Idle:=cycle_zero_idle _ _ _ _ _ Run Zero. rewrite Waiting in Idle. discriminate Idle.
 - have Clear:=waiting_uncanceled _ _ _ _ _ Link Waiting.
   rewrite/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance Clear /=.
   case Write:(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)).
   + exists(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before),(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before). reflexivity.
   + exact(IH(IMCPCWait2SavedInverse.IMCPCWait2SavedInverse.actual_predecessor choices initial whole before after records Run Link Clear Write Waiting)).
Qed.
Print Assumptions actual_saved_exists.
End IMCPCWait2SavedExistence.
