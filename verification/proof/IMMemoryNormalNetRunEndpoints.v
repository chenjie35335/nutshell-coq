From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMMemoryNetBankEndpoints IMPCNormalNetJointInfrastructure.
Module IMMemoryNormalNetRunEndpoints.
Module M:=IMMemoryNetBankEndpoints.IMMemoryNetBankEndpoints.
Module G:=IMMemoryGeneratedExecutionEndpoints.IMMemoryGeneratedExecutionEndpoints.
Module Net:=IMPCNetBankExecutionAssembly.IMPCNetBankExecutionAssembly.
Module Normal:=IMPCObservedNormalNetSuccessorBoundary.IMPCObservedNormalNetSuccessorBoundary.
Module Build:=IMPCNormalNetJointInfrastructure.IMPCNormalNetJointInfrastructure.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Startup:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.
Module Div:=IMObservedDIVCommitBoundary.IMObservedDIVCommitBoundary.
Module Format:=PC45ObservedFormatBoundary.PC45ObservedFormatBoundary.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module C:=LoCircuit.LoCircuit.
(* Only raw execution/environment boundaries occur here. Joint infrastructure,
   RF correspondence, ledgers, queues and checker equality are proved internally. *)
Definition supported_run choices inputs:Prop:=
 lo_assumptions_along choices inputs /\
 (forall initial,Net.initialize choices inputs initial ->
 D.domain choices initial(Prefix.samples inputs) /\
 Startup.domain choices initial(Prefix.samples inputs) /\
 Div.observed_boundary choices inputs initial /\
 Format.observed_format choices inputs initial /\
 Normal.observed_first_successor_raw choices initial(Prefix.samples inputs)) /\
 G.observation_conditions choices inputs.
Theorem generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(R.observation_phase inputs)(C.final_state result) /\
 lo_assert_backend_wbu_checker_assert_17_80 choices(R.observation_phase inputs)(C.final_state result) /\
 lo_assert_backend_wbu_checker_assert_15_82 choices(R.observation_phase inputs)(C.final_state result).
Proof.
 move=>Run[Along[Domains Memory]].
 apply(M.generated_assertions choices inputs result Run Along);last exact Memory.
 move=>initial Init. have[Domain[Reset[Division[Formats Raw]]]]:=Domains initial Init.
 exact(conj(Build.actual_net_infrastructure choices inputs initial Raw)
  (conj Domain(conj Reset(conj Division Formats)))).
Qed.
Print Assumptions generated_assertions.
End IMMemoryNormalNetRunEndpoints.
