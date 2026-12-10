From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances LoExpressionFacts.
From NutProof Require OriginalGPRPolicyConditional IBF101ProtocolSemantics IBF101ProtocolBindings IBF101ProtocolInitialTypes MemoryWidthInitialInactiveSnapshot LoRunPrefixSamples GPRPhaseOriginalBindings LoadSynchronizedReceiptRunSlim.
Module OriginalIBF101ProtocolConditional.
Module M:=IBF101ProtocolSemantics.IBF101ProtocolSemantics.
Module B:=IBF101ProtocolBindings.IBF101ProtocolBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module S:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Local Opaque lo_module_0_stmts C.reg_ids.
(* Only concrete local input/state/prediction controls. No final assertion,
   flush, RF, PC or data equality is an acceptance premise. *)
Definition observation_protocol states:=forall state,C.state_at[::]states=Some state ->M.protocol(C.current_values state)=true.
Definition supported_run choices inputs:=forall result,generated_lo_run choices inputs=Some result ->observation_protocol(C.final_state result).
Lemma canonical_bit id:
 GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_field id=true ->TE.vtyp id X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1.
Proof. exact(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type id). Qed.
Local Opaque LoVerification.LoVerification.complete_types C.type_env TE.vtyp.
Lemma local_property_from_values choices phase state predicate enable:
 Store.acc 51279%num(C.current_values state)=[::predicate] ->
 Store.acc 51280%num(C.current_values state)=[::enable] ->
 (enable=true ->predicate=true) ->
 LoFormalVerification.LoFormalVerification.local_property 101 choices phase[::]lo_module_0_ports lo_module_0_stmts lo_assert_101_enable lo_assert_101_predicate state.
Proof.
 move=>Predicate Enable Safe[_ Enabled].
 rewrite(F.invalid_free_value lo_assert_101_enable choices phase[::](F.PropertyEnable 101)(C.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types(erefl true))in Enabled.
 have Value:=Some_inj Enabled.
 unfold lo_assert_101_enable in Value. rewrite !value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(canonical_bit 51280%num ltac:(vm_compute;reflexivity))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Enable in Value.
 have Active:enable=true by destruct enable;[reflexivity|discriminate Value].
 have Good:=Safe Active. subst predicate.
 split;first exact(canonical_bit 51279%num ltac:(vm_compute;reflexivity)).
 change(Some(Store.acc 51279%num(C.current_values state))=Some[::true]).
 exact (f_equal (@Some bits) Predicate).
Qed.
Lemma asserted_from_equations choices phase states state types:
 C.state_at[::]states=Some state ->
 (forall id typ,List.In(id,typ)B.fields ->TE.vtyp id types=typ) ->
 (forall sink body,List.In(@Snode VarOrder.T sink body)B.statements ->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::]types(C.current_values state)sink body) ->
 observation_protocol states ->lo_assert_frontend_ibf_assert_101 choices phase states.
Proof.
 move=>Root Types Nodes Support.
 have[Flush[Predicate Enable]]:=M.actual_control_values choices phase types(C.current_values state)Types Nodes.
 have Safe:=proj1(M.actual_protocol_iff choices phase types(C.current_values state)Types Nodes)(Support state Root).
 unfold lo_assert_frontend_ibf_assert_101.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 101 choices phase lo_assert_101_enable lo_assert_101_predicate states x0_top_lookup x0_instance_free)).
 rewrite Root. apply(local_property_from_values choices phase state _ _ Predicate Enable).
 move=>Active. have Good:=Safe ltac:(rewrite Enable;exact Active).
 by rewrite Predicate in Good.
Qed.
Theorem initial_conditional choices sample states:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]sample true=Some states ->observation_protocol states ->lo_assert_frontend_ibf_assert_101 choices F.Initial states.
Proof.
 move=>Evaluate Support. have[view _]:=S.successful_initial_view choices sample states Evaluate.
 apply(asserted_from_equations choices F.Initial states(S.state view)(S.types view)(S.root view));last exact Support.
 - exact(IBF101ProtocolInitialTypes.IBF101ProtocolInitialTypes.field_type view).
 - move=>sink body Member. exact(S.nodes view sink body(B.member_pending _ Member)).
Qed.
Theorem generated_assert101 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_frontend_ibf_assert_101 choices(R.observation_phase inputs)(C.final_state result).
Proof.
 move=>Run Supported. have Support:=Supported result Run.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[R.execute_samples]in Execute. injection Execute as Same.
   have Count:LoFormalCircuit.LoFormalCircuit.input_count inputs=0.
   { have E:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples in E. symmetry. exact E. }
   have Phase:R.observation_phase inputs=F.Initial by unfold R.observation_phase;rewrite Count.
   rewrite Phase -Same. apply(initial_conditional choices _ initial Initialize). by rewrite Same.
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have InitializeWhole:R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
   { rewrite Samples. exact Initialize. }
   have[current[records[Execution[State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample tail[::](C.final_state result)Whole InitializeWhole Execute.
   have Phase:R.observation_phase inputs=F.Cycle(P.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold R.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State.
   apply(asserted_from_equations choices _ _(V.view_state(P.actual choices current))(V.view_types(P.actual choices current))(V.view_root(P.actual choices current))).
   + exact(B.field_type(P.actual choices current)).
   + move=>sink body Member. exact(V.view_nodes(P.actual choices current)sink body(B.member_pending _ Member)).
   + by rewrite State.
Qed.
End OriginalIBF101ProtocolConditional.
Print Assumptions OriginalIBF101ProtocolConditional.generated_assert101.
