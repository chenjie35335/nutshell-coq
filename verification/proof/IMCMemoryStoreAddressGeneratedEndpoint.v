From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCMemoryStoreAddressExecutionEndpoint IMCMemoryObservationBoundary IMCMemoryConcreteEventSupport IMCNoExceptionExecutionDomain LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional OriginalX0Assertion.

Module IMCMemoryStoreAddressGeneratedEndpoint.
Definition initialize choices inputs initial:=
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
(* The only memory restrictions concern the payload/address at the actual
   comparison enables. The RF bank remains an internal theorem premise. *)
Definition observation_conditions choices inputs:Prop:=IMCMemoryObservationBoundary.IMCMemoryObservationBoundary.observation_condition choices inputs 80 IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_address_event.
Theorem generated_assert80 choices inputs result:
 generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (forall initial,initialize choices inputs initial ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) ->
 (forall initial,initialize choices inputs initial ->IMCMemoryStoreAddressExecutionEndpoint.IMCMemoryStoreAddressExecutionEndpoint.bank_execution choices inputs initial) ->
 observation_conditions choices inputs ->
 lo_assert_backend_wbu_checker_assert_17_80 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Along Domain Banks PayloadCondition.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result OriginalX0Assertion.x0_top_lookup Run.
 have Init:initialize choices inputs initial:=Initialize.
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Count:LoFormalCircuit.LoFormalCircuit.input_count inputs=0.
   { have E:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples in E. symmetry. exact E. }
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite Count.
   rewrite Phase -Same. exact(IMCMemoryStoreAddressExecutionEndpoint.IMCMemoryStoreAddressExecutionEndpoint.initial_assert80 choices _ initial Initialize).
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have InitWhole:initialize choices inputs initial:=Init.
   have[current[records[Execution[State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample tail[::](LoCircuit.LoCircuit.final_state result)Whole InitWhole Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   have Root:LoCircuit.LoCircuit.state_at[::](LoCircuit.LoCircuit.final_state result)=Some(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
   { rewrite -State. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)). }
   have EvalWhole:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)initial=Some(LoCircuit.LoCircuit.final_state result).
   { rewrite Samples. exact Execute. }
   have Payload:IMCMemoryStoreAddressExecutionEndpoint.IMCMemoryStoreAddressExecutionEndpoint.condition80 choices current.
   { move=>Enabled. apply(PayloadCondition initial(LoCircuit.LoCircuit.final_state result)(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))Init EvalWhole Root).
     rewrite Phase. exact Enabled. }
   have DomainWhole:IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
   { rewrite Samples. exact(Domain initial Init). }
   rewrite Phase -State.
   exact(IMCMemoryStoreAddressExecutionEndpoint.IMCMemoryStoreAddressExecutionEndpoint.actual_assert80 choices inputs initial current records Init Along DomainWhole(Banks initial Init)Execution Payload).
Qed.
End IMCMemoryStoreAddressGeneratedEndpoint.
