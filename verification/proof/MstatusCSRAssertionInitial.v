From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances LoExpressionFacts.
From NutProof Require MstatusCSRAssertionObservation GPRPhaseOriginalInitial GPRPhaseOriginalBindings MemoryWidthInitialInactiveSnapshot UIntForwardingFacts.
Module MstatusCSRAssertionInitial.





Lemma enable_shape k:MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.enable k=
 @Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 8603%num))(@Eref VarOrder.T(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.guard k)))(@Econst VarOrder.T(Fuint 1)[::true]).
Proof. destruct k;reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma commit_off choices phase state k:
 Store.acc 8603%num(LoCircuit.LoCircuit.current_values state)=[::false] ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.number k))lo_module_0_ports lo_module_0_stmts(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.enable k)state.
Proof.
 move=>Zero[_ Value].
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.number k))(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.enable k)(LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Value.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.enable k)choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.number k))(LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types ltac:(destruct k;reflexivity))in Value.
 rewrite enable_shape !value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite X0TypeEnvironment.X0TypeEnvironment.x0_canonical_commit_type(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type _(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.canonical_guards k))in Value.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(andB(andB(andB[::true][::false])(Store.acc(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.guard k)(LoCircuit.LoCircuit.current_values state)))[::true])=Some[::true])in Value.
 have Word:=Some_inj Value. have Heads:=f_equal(head false)Word.
 rewrite !UIntForwardingFacts.UIntForwardingFacts.head_andB in Heads.
 cbn[head]in Heads. rewrite ?andbF ?andbT in Heads. discriminate Heads.
Qed.
Theorem original_initial choices inputs states k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.original k choices LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=>Initialize.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have Zero:=GPRPhaseOriginalInitial.GPRPhaseOriginalInitial.initial_commit_zero choices inputs states(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)Initialize(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view).
 rewrite MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.original_shape. apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.number k)choices LoFormalExpr.LoFormalExpr.Initial(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.enable k)(@Eref VarOrder.T(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.predicate k))states x0_top_lookup x0_instance_free)).
 rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view). move=>Enabled. exfalso. exact(commit_off choices LoFormalExpr.LoFormalExpr.Initial _ k Zero Enabled).
Qed.
End MstatusCSRAssertionInitial.
Print Assumptions MstatusCSRAssertionInitial.original_initial.
