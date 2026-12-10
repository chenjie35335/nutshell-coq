From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMPCWait2SavedInverse IBFRedirectStateCancellation RFInitializationBase.
Module IMPCWait2SavedExistence.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module Inv:=IMPCWait2SavedInverse.IMPCWait2SavedInverse.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Saved:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module ST:=DUTIBFStateBindings.DUTIBFStateBindings.
Module I:=IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Lemma reset_next_idle{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 157%num(A.lane_store view))=false ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 0.
Proof.
 move=>Cache.
 have Alias:=A.lane_reference_connection view 46571%num 1343%num 1
 ltac:(apply IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_pending;cbn[IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_statements List.In];tauto)
 ltac:(apply IBF101ProtocolBindings.IBF101ProtocolBindings.field_type;cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto).
 have[reset ResetWord]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 1343%num 2%num
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.statement_pending;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.statements List.In];tauto)
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 have Reset:is_zero(Store.acc 46571%num(A.lane_store view))=false.
 { rewrite(FetchResetAliases.FetchResetAliases.cache_reset_equal view)-(FetchResetAliases.FetchResetAliases.shared_reset view)ResetWord in Cache.
   rewrite Alias ResetWord. destruct reset;[reflexivity|discriminate Cache]. }
 have[word[Value Next]]:=A.lane_driver_value view 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix ST.state_drive_prefix ST.state_drive_suffix ST.state_driver_body ST.state_decl_split ST.state_drive_split ST.state_reg_member ST.state_decl_before ST.state_decl_after ST.state_drive_after.
 rewrite(F.invalid_free_value ST.state_driver_body choices phase[::](F.ConnectionBody 51294%num)(A.lane_store view)(V.view_types view)Logic.eq_refl)in Value.
 unfold ST.state_driver_body in Value. rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(I.actual_type view 51293%num(Fuint 2)ltac:(cbn[I.fields List.In];tauto))!P.value_ref P.value_literal Reset in Value.
 change(Some(from_nat 2 0)=Some word)in Value. injection Value as Same. rewrite -Same in Next. exact Next.
Qed.
Lemma waiting_uncanceled choices initial whole before after:
 E.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(Debt.point_store choices after)=from_nat 2 2 ->
 Cancel.cancel(Debt.point_store choices before)=false.
Proof.
 move=>Link Waiting. have Next:=Inv.point_next_state _ _ _ _ _ Link Waiting.
 case Flag:(Cancel.cancel(Debt.point_store choices before));last reflexivity.
 have[Reset|Redirect]:=Cancel.cancel_true _ Flag.
 - have Idle:=reset_next_idle(E.actual choices before)Reset. rewrite Next in Idle. discriminate Idle.
 - have Idle:=IBFRedirectStateCancellation.IBFRedirectStateCancellation.redirect_next_idle(E.actual choices before)Redirect.
   rewrite Next in Idle. discriminate Idle.
Qed.
Lemma cycle_zero_idle choices initial whole current records:
 S.execution choices initial whole current records ->E.cycle choices current=0 ->
 Store.acc 51294%num(Debt.point_store choices current)=from_nat 2 0.
Proof.
 move=>Execution. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past Link Eval];move=>ZeroCycle.
 - have[root[Root[_ Zero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix Logic.eq_refl ST.state_decl_split ST.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame Init.
   change(Store.acc 51294%num(A.lane_store view)=from_nat 2 0).
   rewrite(A.lane_current_carry view 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix root Root ST.state_decl_split ST.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame)Zero. reflexivity.
 - destruct Link. discriminate ZeroCycle.
Qed.
Theorem actual_saved_exists choices initial whole current ledger:
 Gen.history choices initial whole current ledger ->
 Store.acc 51294%num(Debt.point_store choices current)=from_nat 2 2 ->
 exists id store,Gen.saved_source ledger=Some(id,store).
Proof.
 move=>History. induction History as[current records Run Zero|before after old records History IH Run Link Eval];move=>Waiting.
 - have Idle:=cycle_zero_idle _ _ _ _ _ Run Zero. rewrite Waiting in Idle. discriminate Idle.
 - have Clear:=waiting_uncanceled _ _ _ _ _ Link Waiting.
   rewrite/Gen.advance Clear /=.
   case Write:(Saved.overwrite(Debt.point_store choices before)).
   + exists(E.cycle choices before),(Debt.point_store choices before). reflexivity.
   + exact(IH(Inv.actual_predecessor choices initial whole before after records Run Link Clear Write Waiting)).
Qed.
Print Assumptions actual_saved_exists.
End IMPCWait2SavedExistence.
