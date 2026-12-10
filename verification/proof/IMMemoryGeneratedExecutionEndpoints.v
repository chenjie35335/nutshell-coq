From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedQueueProjection IMBankMemoryObservationStep RFPhaseCorrespondence RFPhaseIndexedReadBridge RFOperandIndexedReadBridge IMNoExceptionStoreDataIndexedAssertionStep IMNoExceptionStoreAddressIndexedAssertionStep IMNoExceptionLoadAddressIndexedAssertionStep.
From NutProof Require MemoryAddressFirstInactive MemoryStoreDataAssertionBridge MemoryStoreDataEnableWidthGate MemoryWidthEnableReferenceValid ReferenceMemoryActiveInstruction CheckerValidInitialization OriginalMemoryAddressInitial MemoryWidthInitialInactiveSnapshot MemoryWidthInitialInactiveValues OriginalX0Assertion LoRootInstances IMBankMemorySameExecutionStep.
From NutProof Require IMMemorySameExecutionEndpoints LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional.
Module IMMemoryGeneratedExecutionEndpoints.
Module E:=IMMemorySameExecutionEndpoints.IMMemorySameExecutionEndpoints.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Obs:=IMNoExceptionMemoryObservationBoundary.IMNoExceptionMemoryObservationBoundary.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Definition initialize choices inputs initial:=
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial.
(* The only memory restrictions concern the payload/address at the actual
   comparison enables. The RF bank remains an internal theorem premise. *)
Definition observation_conditions choices inputs:Prop:=
 Obs.observation_condition choices inputs 79 Obs.payload_compatible /\
 Obs.observation_condition choices inputs 80(fun store=>MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryStoreAddressFourEventSupport.MemoryStoreAddressFourEventSupport.virtual_address store)) /\
 Obs.observation_condition choices inputs 82(fun store=>MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryOrdinaryLoadAddressEventSupport.MemoryOrdinaryLoadAddressEventSupport.virtual_address store)).
Theorem generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (forall initial,initialize choices inputs initial ->D.domain choices initial(Prefix.samples inputs)) ->
 (forall initial,initialize choices inputs initial ->E.bank_execution choices inputs initial) ->
 observation_conditions choices inputs ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(R.observation_phase inputs)(C.final_state result) /\
 lo_assert_backend_wbu_checker_assert_17_80 choices(R.observation_phase inputs)(C.final_state result) /\
 lo_assert_backend_wbu_checker_assert_15_82 choices(R.observation_phase inputs)(C.final_state result).
Proof.
 move=>Run Along Domain Banks [PayloadCondition[StoreCondition LoadCondition]].
 have[initial[Initialize Execute]]:=Prefix.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result OriginalX0Assertion.x0_top_lookup Run.
 have Init:initialize choices inputs initial:=Initialize.
 destruct(Prefix.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[R.execute_samples]in Execute. injection Execute as Same.
   have Count:R.input_count inputs=0.
   { have E:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples in E. symmetry. exact E. }
   have Phase:R.observation_phase inputs=F.Initial by unfold R.observation_phase;rewrite Count.
   rewrite Phase -Same. exact(E.initial_assertions choices _ initial Initialize).
 - have Whole:Prefix.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have InitWhole:initialize choices inputs initial:=Init.
   have[current[records[Execution[State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample tail[::](C.final_state result)Whole InitWhole Execute.
   have Phase:R.observation_phase inputs=F.Cycle(P.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold R.observation_phase. by rewrite -Count Cycle. }
   have Root:C.state_at[::](C.final_state result)=Some(V.view_state(P.actual choices current)).
   { rewrite -State. exact(V.view_root(P.actual choices current)). }
   have EvalWhole:R.execute_samples choices 0[::lo_module_0]0%num(Prefix.samples inputs)initial=Some(C.final_state result).
   { rewrite Samples. exact Execute. }
   have Payload:E.condition79 choices current.
   { move=>Enabled. apply(PayloadCondition initial(C.final_state result)(V.view_state(P.actual choices current))Init EvalWhole Root).
     rewrite Phase. exact Enabled. }
   have StoreAddress:E.condition80 choices current.
   { move=>Enabled. apply(StoreCondition initial(C.final_state result)(V.view_state(P.actual choices current))Init EvalWhole Root).
     rewrite Phase. exact Enabled. }
   have LoadAddress:E.condition82 choices current.
   { move=>Enabled. apply(LoadCondition initial(C.final_state result)(V.view_state(P.actual choices current))Init EvalWhole Root).
     rewrite Phase. exact Enabled. }
   have DomainWhole:D.domain choices initial(Prefix.samples inputs).
   { rewrite Samples. exact(Domain initial Init). }
   rewrite Phase -State.
   exact(conj(E.actual_assert79 choices inputs initial current records Init Along DomainWhole(Banks initial Init)Execution Payload)
    (conj(E.actual_assert80 choices inputs initial current records Init Along DomainWhole(Banks initial Init)Execution StoreAddress)
    (E.actual_assert82 choices inputs initial current records Init Along DomainWhole(Banks initial Init)Execution LoadAddress))).
Qed.
Print Assumptions generated_assertions.
End IMMemoryGeneratedExecutionEndpoints.
