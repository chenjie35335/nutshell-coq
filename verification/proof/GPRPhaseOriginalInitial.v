From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances.
From NutProof Require GPRPhaseOriginalAssertions MemoryWidthInitialInactiveSnapshot MemoryWidthInitialInactiveValues CheckerValidInitialization ReferenceValidTypes ReferenceValidCommit.
Module GPRPhaseOriginalInitial.





Lemma false_commit_not_enabled choices phase actual r:List.In r GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows ->
 Store.acc 8603%num(LoCircuit.LoCircuit.current_values actual)=[::false] ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r))lo_module_0_ports lo_module_0_stmts(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.enable r)actual.
Proof.
 move=>Member Zero Enabled.
 have[Commit _]:=GPRPhaseOriginalAssertions.GPRPhaseOriginalAssertions.enable_bits choices phase actual r Member Enabled.
 rewrite Zero in Commit. discriminate Commit.
Qed.
Theorem initial_commit_zero choices inputs states actual:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 LoCircuit.LoCircuit.state_at[::]states=Some actual ->Store.acc 8603%num(LoCircuit.LoCircuit.current_values actual)=[::false].
Proof.
 move=>Initialize Root.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have[state[Found[Current Next]]]:=CheckerValidInitialization.CheckerValidInitialization.initial_checker_valid_zero choices inputs states Initialize.
 have Same:state=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view.
 { rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)in Found. injection Found. exact(fun Equal=>Logic.eq_sym Equal). }
 subst state.
 have Typ:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.commit_wire_type view 8603%num ltac:(cbn[ReferenceValidTypes.reference_valid_runtime_wires List.In];tauto).
 have Connection:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view 8603%num(@Eref VarOrder.T 8388%num)ltac:(apply ReferenceValidCommit.reference_valid_connection_pending;cbn[ReferenceValidCommit.reference_valid_connections List.In];tauto).
 have Word:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.connection_one view 8603%num 8388%num Typ ltac:(unfold MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.store;rewrite Current;reflexivity)Connection.
 have Equal:actual=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view.
 { rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)in Root. injection Root. exact(fun Equal=>Logic.eq_sym Equal). }
 subst actual. exact Word.
Qed.
Theorem initial_enables_inactive choices inputs states actual:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 LoCircuit.LoCircuit.state_at[::]states=Some actual ->
 List.Forall(fun r=>~LoFormalVerification.LoFormalVerification.expr_true choices LoFormalExpr.LoFormalExpr.Initial[::](LoFormalExpr.LoFormalExpr.PropertyEnable(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r))lo_module_0_ports lo_module_0_stmts(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.generated_enable(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r))actual)GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows.
Proof.
 move=>Initialize Root. have Zero:=initial_commit_zero choices inputs states actual Initialize Root.
 apply List.Forall_forall. move=>r Member.
 rewrite(proj1(List.Forall_forall _ _)GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.generated_enables r Member).
 exact(false_commit_not_enabled choices LoFormalExpr.LoFormalExpr.Initial actual r Member Zero).
Qed.
Theorem initial_all_assertions choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 List.Forall(fun r=>GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r)choices LoFormalExpr.LoFormalExpr.Initial states)GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows.
Proof.
 move=>Initialize. have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have Root:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view.
 have Zero:=initial_commit_zero choices inputs states(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)Initialize Root.
 apply List.Forall_forall. move=>r Member.
 rewrite(proj1(List.Forall_forall _ _)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assertions choices LoFormalExpr.LoFormalExpr.Initial states)r Member).
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r)choices LoFormalExpr.LoFormalExpr.Initial(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.enable r)(@Eref VarOrder.T(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.predicate r))states x0_top_lookup x0_instance_free)).
 rewrite Root. move=>Enabled.
 exfalso. exact(false_commit_not_enabled choices LoFormalExpr.LoFormalExpr.Initial(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)r Member Zero Enabled).
Qed.
Print Assumptions initial_all_assertions.
Print Assumptions initial_enables_inactive.
End GPRPhaseOriginalInitial.
