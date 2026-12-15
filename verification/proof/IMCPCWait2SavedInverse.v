From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMCPCGeneratedSavedSource IBFCarryPCOwnerHistory FetchResetAliases IMCExtraSixRequestFirstCF IBFExtraTwoInverseControl IBFExtraTwoInverseStep IBFIdleNoFireClassification DUTIBFStateBindings IBFExtraOffsetRegisterStep CFNoCaptureControlFacts.
Module IMCPCWait2SavedInverse.












Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem control_from_next:
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 2 ->
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2.
Proof.
 move=>Reset Idle.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 unfold NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.actual_type view 51293%num(Fuint 2)ltac:(cbn[NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.fields List.In];tauto))!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 change(Some(Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Value.
 injection Value as Same. rewrite Next -Same in Idle.
 have Width:size(Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51293 view)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 2 _ Width)in Idle.
Qed.
Theorem no_overwrite_predecessor:
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false ->
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 2 2.
Proof.
 move=>NoWrite.
 rewrite(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51293 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51339 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51355 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51423 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51434 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51437 view)
 (NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51354 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51370 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51395 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51399 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51403 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51369 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51380 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51379 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51385 view).
 unfold IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite in NoWrite.
 case:(is_zero(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51363%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51391%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51397%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51419%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoWrite|-*;
 cbn in NoWrite;try discriminate NoWrite;
 repeat match goal with |-context[is_zero ?v]=>case:(is_zero v)end;
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;try discriminate;intro Same;exact Same.
Qed.
End Actual.
Theorem point_next_state choices initial whole before after:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2 2 ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=from_nat 2 2.
Proof.
 move=>Link Idle.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 rewrite -(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame). exact Idle.
Qed.
Theorem actual_predecessor choices initial whole before after records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2 2 ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 2.
Proof.
 move=>Run Link Clear NoWrite Waiting.
 have[CacheReset Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Clear.
 have Reset1343:is_zero(Store.acc 1343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { by rewrite(FetchResetAliases.FetchResetAliases.shared_reset(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))-(FetchResetAliases.FetchResetAliases.cache_reset_equal(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). }
 have ResetIBF:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46571%num 1343%num ltac:(apply IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_pending;cbn[IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_statements List.In];tauto)Reset1343.
 have Control:=control_from_next(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)ResetIBF(point_next_state choices initial whole before after Link Waiting).
 have Old:=no_overwrite_predecessor(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)NoWrite Control.
 by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 2 _(NutProof.IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.state_size choices initial whole before records Run))in Old.
Qed.
Theorem span_waiting choices initial whole first current:
 IMCPCGeneratedSavedSource.IMCPCGeneratedSavedSource.span choices initial whole first current ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 2 ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices first))=from_nat 2 2 /\
 IMCWait2RequestAnchorSpan.IMCWait2RequestAnchorSpan.span choices initial whole first current.
Proof.
 move=>Path. induction Path as[current|first before after records Path IH Run Link Clear NoWrite];move=>Waiting.
 - split;first exact Waiting. constructor.
 - have Before:=actual_predecessor choices initial whole before after records Run Link Clear NoWrite Waiting.
   have[Start Prefix]:=IH Before. split;first exact Start.
   exact(IMCWait2RequestAnchorSpan.IMCWait2RequestAnchorSpan.step choices initial whole first before after records Prefix Run Link Before Clear).
Qed.
Theorem actual_saved_wait2_origin choices initial whole current ledger id store:
 IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole current ledger ->
 IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger=Some(id,store) ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 2 ->
 exists producer first records,
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole producer records /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices producer=id /\NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)=store /\
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel store=false /\
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite store=true /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer first /\
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices first))=from_nat 2 2 /\
 IMCWait2RequestAnchorSpan.IMCWait2RequestAnchorSpan.span choices initial whole first current.
Proof.
 move=>History Source Waiting.
 have[producer[first[records[Run[Cycle[Store[Clear[Write[Link Path]]]]]]]]]:=IMCPCGeneratedSavedSource.IMCPCGeneratedSavedSource.actual_origin choices initial whole current ledger History id store Source.
 have[First Span]:=span_waiting choices initial whole first current Path Waiting.
 exists producer,first,records. exact(conj Run(conj Cycle(conj Store(conj Clear(conj Write(conj Link(conj First Span))))))).
Qed.
Print Assumptions actual_saved_wait2_origin.
Print Assumptions actual_predecessor.
Print Assumptions span_waiting.
End IMCPCWait2SavedInverse.
