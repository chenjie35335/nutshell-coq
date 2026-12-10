From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionStoreBareAddressIndexedStep IMNoExceptionMemoryRFProgress MemoryActualTraceLedger MemoryStoreAddressAssertionBridge MemoryCanonicalAddress39.
From NutProof Require IMNoExceptionMemoryDecodedIM IMReferenceMemoryOrdinarySelection MemoryStoreAddressAssertionBridge MemoryStoreAddressEnableWidthGate.
From NutProof Require RFOperandIndexedReadBridge.
(* Local query IH only: never a supported_run environment restriction. *)
Module IMNoExceptionStoreAddressIndexedAssertionStep.
Module P:= EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:= LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module RF:= IMActualAllLoadsRFProgress.IMActualAllLoadsRFProgress.
Module G:= IMNoExceptionMemoryRFProgress.IMNoExceptionMemoryRFProgress.
Module D:= IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module EF:= EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module Trace:= EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module Q:= MemoryQueueControlEdge.MemoryQueueControlEdge.
Module A:= ActualRegisterLane.ActualRegisterLane.
Module V:= ActualFlatEdgeView.ActualFlatEdgeView.
Module C:= LoCircuit.LoCircuit.
Module R:= LoFormalCircuit.LoFormalCircuit.
Module F:= LoFormalExpr.LoFormalExpr.
Module Prefix:= LoRunPrefixSamples.LoRunPrefixSamples.
Theorem actual_joint_step choices inputs initial before after:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true= Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(Prefix.samples inputs) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(F.Cycle(P.cycle choices after))[::](F.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(V.view_state(P.actual choices after)) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(to_nat(Store.acc 21679%num(A.lane_store(P.actual choices after))))(V.view_state(P.actual choices before))) ->
 P.link Q.StoreQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::]
 (P.states choices before)(P.inputs choices after)false= Some(P.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(F.Cycle(P.cycle choices after))[::](F.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(V.view_state(P.actual choices after)) ->
 MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryStoreAddressFourEventSupport.MemoryStoreAddressFourEventSupport.virtual_address(A.lane_store(P.actual choices after)))) ->
 lo_assert_backend_wbu_checker_assert_17_80 choices(F.Cycle(P.cycle choices after))(P.states choices after).
Proof.
 move=>Init Along Domain Sources Link Evaluate Canonical.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual PrefixRun NextTrace].
 cbn[P.point_of P.cycle P.states P.inputs P.actual]in Evaluate,Canonical,Sources|-*.
 have OldTrace:= EF.projects_trace Q.StoreQueue choices initial(Prefix.samples inputs)k older i0 s0 v0 tokens stores entry labels cache query output Actual.
 have[events Ledger]:= MemoryActualTraceLedger.MemoryActualTraceLedger.from_trace Q.StoreQueue choices initial(Prefix.samples inputs)k s0 tokens stores entry labels cache query output OldTrace.
 have Reached:= Trace.current_reached Q.StoreQueue choices initial(Prefix.samples inputs)k s0 tokens stores entry labels cache query output OldTrace(V.view_state v0)(V.view_root v0).
 apply(MemoryStoreAddressAssertionBridge.MemoryStoreAddressAssertionBridge.write_from_address_equality v1). move=>Enabled.
 have Related:=Sources Enabled.
 have Width:= MemoryStoreAddressEnableWidthGate.MemoryStoreAddressEnableWidthGate.address_enable_width_enable v1 Enabled.
 have MemoryValid:= MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid v1 Width.
 have[RefValid Rest]:= ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked v1(or_introl MemoryValid).
 have ReachedAfter:= Trace.current_reached Q.StoreQueue choices initial(Prefix.samples inputs)k.+1 s1 _ _ _ _ _ _ _ NextTrace(V.view_state v1)(V.view_root v1).
 have DecodedIM:= IMNoExceptionMemoryDecodedIM.IMNoExceptionMemoryDecodedIM.reached_decoded choices inputs initial k.+1 s0 i1 s1 v1 Init Domain ReachedAfter RefValid.
 have Ordinary:= IMReferenceMemoryOrdinarySelection.IMReferenceMemoryOrdinarySelection.write_ordinary v1 DecodedIM MemoryValid.
 have Restriction:= Canonical Enabled.
 have Next:= EF.execution_next Q.StoreQueue choices initial(Prefix.samples inputs)k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual PrefixRun NextTrace.
 destruct Ordinary as[n[Bound Pattern]].
 have Event:= conj Bound(conj Pattern Restriction).
 exact(IMNoExceptionStoreBareAddressIndexedStep.IMNoExceptionStoreBareAddressIndexedStep.supported_store_address v0 v1 tokens stores events inputs initial _ _ _ _ _ Ledger Init Along Domain Next Evaluate Enabled (ex_intro _ n Event) Related).
Qed.
End IMNoExceptionStoreAddressIndexedAssertionStep.
Print Assumptions IMNoExceptionStoreAddressIndexedAssertionStep.actual_joint_step.
