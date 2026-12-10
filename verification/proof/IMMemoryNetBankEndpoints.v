From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMMemorySameExecutionEndpoints IMMemoryGeneratedExecutionEndpoints IMPCNetBankExecutionAssembly.
Module IMMemoryNetBankEndpoints.
Module E:=IMMemorySameExecutionEndpoints.IMMemorySameExecutionEndpoints.
Module Net:=IMPCNetBankExecutionAssembly.IMPCNetBankExecutionAssembly.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Startup:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.
Module Boundary:=IMObservedDIVCommitBoundary.IMObservedDIVCommitBoundary.
Module Format:=PC45ObservedFormatBoundary.PC45ObservedFormatBoundary.
Module F:=LoFormalExpr.LoFormalExpr.
(* The provider is discharged by the existing simultaneous RF/ledger theorem.
   Its remaining joint-observation infrastructure is shared with the PC line. *)
Theorem bank_from_net choices inputs initial:
 Net.actual_joint_observation_infrastructure choices inputs initial ->
 Net.initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 D.domain choices initial(Prefix.samples inputs) ->
 Startup.domain choices initial(Prefix.samples inputs) ->
 Boundary.observed_boundary choices inputs initial ->Format.observed_format choices inputs initial ->
 E.bank_execution choices inputs initial.
Proof.
 move=>Infrastructure Init Along Domain Reset Div Formats current records Run.
 have[events[Ledger Bank]]:=Net.execution_bank choices inputs initial Infrastructure Init Along Domain Reset Div Formats current records Run.
 exact Bank.
Qed.
Theorem original_at_point choices inputs initial current records:
 Net.actual_joint_observation_infrastructure choices inputs initial ->
 Net.initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 D.domain choices initial(Prefix.samples inputs) ->
 Startup.domain choices initial(Prefix.samples inputs) ->
 Boundary.observed_boundary choices inputs initial ->Format.observed_format choices inputs initial ->
 S.execution choices initial(Prefix.samples inputs)current records ->
 E.condition79 choices current ->E.condition80 choices current ->E.condition82 choices current ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(F.Cycle(P.cycle choices current))(P.states choices current) /\
 lo_assert_backend_wbu_checker_assert_17_80 choices(F.Cycle(P.cycle choices current))(P.states choices current) /\
 lo_assert_backend_wbu_checker_assert_15_82 choices(F.Cycle(P.cycle choices current))(P.states choices current).
Proof.
 move=>Infrastructure Init Along Domain Reset Div Formats Run Payload StoreAddress LoadAddress.
 have Bank:=bank_from_net choices inputs initial Infrastructure Init Along Domain Reset Div Formats.
 exact(conj(E.actual_assert79 choices inputs initial current records Init Along Domain Bank Run Payload)
  (conj(E.actual_assert80 choices inputs initial current records Init Along Domain Bank Run StoreAddress)
  (E.actual_assert82 choices inputs initial current records Init Along Domain Bank Run LoadAddress))).
Qed.
Module Generated:=IMMemoryGeneratedExecutionEndpoints.IMMemoryGeneratedExecutionEndpoints.
Theorem generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (forall initial,Net.initialize choices inputs initial ->
 Net.actual_joint_observation_infrastructure choices inputs initial /\
 D.domain choices initial(Prefix.samples inputs) /\
 Startup.domain choices initial(Prefix.samples inputs) /\
 Boundary.observed_boundary choices inputs initial /\Format.observed_format choices inputs initial) ->
 Generated.observation_conditions choices inputs ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result) /\
 lo_assert_backend_wbu_checker_assert_17_80 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result) /\
 lo_assert_backend_wbu_checker_assert_15_82 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Along Support Conditions.
 apply(Generated.generated_assertions choices inputs result Run Along).
 - move=>initial Init. exact(proj1(proj2(Support initial Init))).
 - move=>initial Init. have[Infrastructure[Domain[Reset[Div Formats]]]]:=Support initial Init.
   exact(bank_from_net choices inputs initial Infrastructure Init Along Domain Reset Div Formats).
 - exact Conditions.
Qed.
Print Assumptions original_at_point.
Print Assumptions generated_assertions.
End IMMemoryNetBankEndpoints.
