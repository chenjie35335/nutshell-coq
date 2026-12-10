From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMPCGeneratedSavedSource IBFCarryPCOwnerHistory FetchResetAliases IMExtraSixRequestFirstCF IBFExtraTwoInverseControl IBFExtraTwoInverseStep IBFIdleNoFireClassification DUTIBFStateBindings IBFExtraOffsetRegisterStep CFNoCaptureControlFacts.
Module IMPCWait2SavedInverse.
Module I:=IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.
Module Common:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.
Module N:=IBFIdleNoFireClassification.IBFIdleNoFireClassification.
Module Quiet:=CFNoCaptureControlFacts.CFNoCaptureControlFacts.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module ST:=DUTIBFStateBindings.DUTIBFStateBindings.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem control_from_next:
 is_zero(Store.acc 46571%num(A.lane_store view))=true ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 2 ->
 Store.acc 51293%num(A.lane_store view)=from_nat 2 2.
Proof.
 move=>Reset Idle.
 have[word[Value Next]]:=A.lane_driver_value view 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix ST.state_drive_prefix ST.state_drive_suffix ST.state_driver_body ST.state_decl_split ST.state_drive_split ST.state_reg_member ST.state_decl_before ST.state_decl_after ST.state_drive_after.
 rewrite(F.invalid_free_value ST.state_driver_body choices phase[::](F.ConnectionBody 51294%num)(A.lane_store view)(V.view_types view)Logic.eq_refl)in Value.
 unfold ST.state_driver_body in Value. rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(I.actual_type view 51293%num(Fuint 2)ltac:(cbn[I.fields List.In];tauto))!P.value_ref P.value_literal Reset in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 change(Some(Store.acc 51293%num(A.lane_store view))=Some word)in Value.
 injection Value as Same. rewrite Next -Same in Idle.
 have Width:size(Store.acc 51293%num(A.lane_store view))= 2 by rewrite(I.value_51293 view)P.fit_uint_low size_low.
 by rewrite(P.fit_at_width 2 _ Width)in Idle.
Qed.
Theorem no_overwrite_predecessor:
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(A.lane_store view)=false ->
 Store.acc 51293%num(A.lane_store view)=from_nat 2 2 ->
 C.fit(Fuint 2)(Store.acc 51294%num(A.lane_store view))=from_nat 2 2.
Proof.
 move=>NoWrite.
 rewrite(I.value_51293 view)(I.value_51339 view)(I.value_51355 view)(I.value_51423 view)(I.value_51434 view)(I.value_51437 view)
 (I.value_51354 view)(I.value_51370 view)(I.value_51395 view)(I.value_51399 view)(I.value_51403 view)(I.value_51369 view)(I.value_51380 view)(I.value_51379 view)(I.value_51385 view).
 unfold IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite in NoWrite.
 case:(is_zero(Store.acc 51334%num(A.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51345%num(A.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51363%num(A.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51391%num(A.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51397%num(A.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51419%num(A.lane_store view)))in NoWrite|-*;
 case:(is_zero(Store.acc 51424%num(A.lane_store view)))in NoWrite|-*;
 cbn in NoWrite;try discriminate NoWrite;
 repeat match goal with |-context[is_zero ?v]=>case:(is_zero v)end;
 rewrite ?P.fit_idempotent;try discriminate;intro Same;exact Same.
Qed.
End Actual.
Theorem point_next_state choices initial whole before after:
 E.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(A.lane_store (E.actual choices after))=from_nat 2 2 ->
 Store.acc 51294%num(C.next_registers(V.view_state(E.actual choices before)))=from_nat 2 2.
Proof.
 move=>Link Idle.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 rewrite -(A.lane_current_carry v1 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix(V.view_state v0)(V.view_root v0)ST.state_decl_split ST.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame). exact Idle.
Qed.
Theorem actual_predecessor choices initial whole before after records:
 S.execution choices initial whole before records ->
 E.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMFetchActivePendingStep.IMFetchActivePendingStep.cancel(A.lane_store(E.actual choices before))=false ->
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(A.lane_store(E.actual choices before))=false ->
 Store.acc 51294%num(A.lane_store(E.actual choices after))=from_nat 2 2 ->
 Store.acc 51294%num(A.lane_store(E.actual choices before))=from_nat 2 2.
Proof.
 move=>Run Link Clear NoWrite Waiting.
 have[CacheReset Redirect]:=IMFetchActivePendingStep.IMFetchActivePendingStep.cancel_false _ Clear.
 have Reset1343:is_zero(Store.acc 1343%num(A.lane_store(E.actual choices before)))=true.
 { by rewrite(FetchResetAliases.FetchResetAliases.shared_reset(E.actual choices before))-(FetchResetAliases.FetchResetAliases.cache_reset_equal(E.actual choices before)). }
 have ResetIBF:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero(E.actual choices before)46571%num 1343%num ltac:(apply IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_pending;cbn[IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_statements List.In];tauto)Reset1343.
 have Control:=control_from_next(E.actual choices before)ResetIBF(point_next_state choices initial whole before after Link Waiting).
 have Old:=no_overwrite_predecessor(E.actual choices before)NoWrite Control.
 by rewrite(P.fit_at_width 2 _(Common.state_size choices initial whole before records Run))in Old.
Qed.
Theorem span_waiting choices initial whole first current:
 IMPCGeneratedSavedSource.IMPCGeneratedSavedSource.span choices initial whole first current ->
 Store.acc 51294%num(A.lane_store(E.actual choices current))=from_nat 2 2 ->
 Store.acc 51294%num(A.lane_store(E.actual choices first))=from_nat 2 2 /\
 IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.span choices initial whole first current.
Proof.
 move=>Path. induction Path as[current|first before after records Path IH Run Link Clear NoWrite];move=>Waiting.
 - split;first exact Waiting. constructor.
 - have Before:=actual_predecessor choices initial whole before after records Run Link Clear NoWrite Waiting.
   have[Start Prefix]:=IH Before. split;first exact Start.
   exact(IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.step choices initial whole first before after records Prefix Run Link Before Clear).
Qed.
Theorem actual_saved_wait2_origin choices initial whole current ledger id store:
 IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.history choices initial whole current ledger ->
 IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.saved_source ledger=Some(id,store) ->
 Store.acc 51294%num(A.lane_store(E.actual choices current))=from_nat 2 2 ->
 exists producer first records,
 S.execution choices initial whole producer records /\
 E.cycle choices producer=id /\A.lane_store(E.actual choices producer)=store /\
 IMFetchActivePendingStep.IMFetchActivePendingStep.cancel store=false /\
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite store=true /\
 E.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer first /\
 Store.acc 51294%num(A.lane_store(E.actual choices first))=from_nat 2 2 /\
 IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.span choices initial whole first current.
Proof.
 move=>History Source Waiting.
 have[producer[first[records[Run[Cycle[Store[Clear[Write[Link Path]]]]]]]]]:=IMPCGeneratedSavedSource.IMPCGeneratedSavedSource.actual_origin choices initial whole current ledger History id store Source.
 have[First Span]:=span_waiting choices initial whole first current Path Waiting.
 exists producer,first,records. exact(conj Run(conj Cycle(conj Store(conj Clear(conj Write(conj Link(conj First Span))))))).
Qed.
Print Assumptions actual_saved_wait2_origin.
Print Assumptions actual_predecessor.
Print Assumptions span_waiting.
End IMPCWait2SavedInverse.
