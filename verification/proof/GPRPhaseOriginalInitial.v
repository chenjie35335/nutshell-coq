From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances.
From NutProof Require GPRPhaseOriginalAssertions MemoryWidthInitialInactiveSnapshot MemoryWidthInitialInactiveValues CheckerValidInitialization ReferenceValidTypes ReferenceValidCommit.
Module GPRPhaseOriginalInitial.
Module B:=GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.
Module S:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.
Module W:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Lemma false_commit_not_enabled choices phase actual r:List.In r B.rows ->
 Store.acc 8603%num(C.current_values actual)=[::false] ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices phase[::](F.PropertyEnable(B.number r))lo_module_0_ports lo_module_0_stmts(B.enable r)actual.
Proof.
 move=>Member Zero Enabled.
 have[Commit _]:=GPRPhaseOriginalAssertions.GPRPhaseOriginalAssertions.enable_bits choices phase actual r Member Enabled.
 rewrite Zero in Commit. discriminate Commit.
Qed.
Theorem initial_commit_zero choices inputs states actual:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 C.state_at[::]states=Some actual ->Store.acc 8603%num(C.current_values actual)=[::false].
Proof.
 move=>Initialize Root.
 have[view _]:=S.successful_initial_view choices inputs states Initialize.
 have[state[Found[Current Next]]]:=CheckerValidInitialization.CheckerValidInitialization.initial_checker_valid_zero choices inputs states Initialize.
 have Same:state=S.state view.
 { rewrite(S.root view)in Found. injection Found. exact(fun Equal=>Logic.eq_sym Equal). }
 subst state.
 have Typ:=W.commit_wire_type view 8603%num ltac:(cbn[ReferenceValidTypes.reference_valid_runtime_wires List.In];tauto).
 have Connection:=S.connections view 8603%num(@Eref VarOrder.T 8388%num)ltac:(apply ReferenceValidCommit.reference_valid_connection_pending;cbn[ReferenceValidCommit.reference_valid_connections List.In];tauto).
 have Word:=W.connection_one view 8603%num 8388%num Typ ltac:(unfold W.store;rewrite Current;reflexivity)Connection.
 have Equal:actual=S.state view.
 { rewrite(S.root view)in Root. injection Root. exact(fun Equal=>Logic.eq_sym Equal). }
 subst actual. exact Word.
Qed.
Theorem initial_enables_inactive choices inputs states actual:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 C.state_at[::]states=Some actual ->
 List.Forall(fun r=>~LoFormalVerification.LoFormalVerification.expr_true choices F.Initial[::](F.PropertyEnable(B.number r))lo_module_0_ports lo_module_0_stmts(B.generated_enable(B.number r))actual)B.rows.
Proof.
 move=>Initialize Root. have Zero:=initial_commit_zero choices inputs states actual Initialize Root.
 apply List.Forall_forall. move=>r Member.
 rewrite(proj1(List.Forall_forall _ _)B.generated_enables r Member).
 exact(false_commit_not_enabled choices F.Initial actual r Member Zero).
Qed.
Theorem initial_all_assertions choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 List.Forall(fun r=>B.original_assert(B.number r)choices F.Initial states)B.rows.
Proof.
 move=>Initialize. have[view _]:=S.successful_initial_view choices inputs states Initialize.
 have Root:=S.root view.
 have Zero:=initial_commit_zero choices inputs states(S.state view)Initialize Root.
 apply List.Forall_forall. move=>r Member.
 rewrite(proj1(List.Forall_forall _ _)(B.original_assertions choices F.Initial states)r Member).
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(B.number r)choices F.Initial(B.enable r)(@Eref VarOrder.T(B.predicate r))states x0_top_lookup x0_instance_free)).
 rewrite Root. move=>Enabled.
 exfalso. exact(false_commit_not_enabled choices F.Initial(S.state view)r Member Zero Enabled).
Qed.
Print Assumptions initial_all_assertions.
Print Assumptions initial_enables_inactive.
End GPRPhaseOriginalInitial.
