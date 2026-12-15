From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCMemoryBankExecution GPRPhaseOriginalResetAssertions GPRPhaseOriginalInitial GPRPhaseOriginalBindings LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional OriginalX0Assertion.

From NutProof Require IMCPCNormalNetJointInfrastructure IMCOriginalPC45HeadInfrastructureAssembly IMCGPRBankGeneratedEndpoint IMCMemoryStoreDataGeneratedEndpoint IMCMemoryStoreAddressGeneratedEndpoint IMCMemoryLoadAddressGeneratedEndpoint IMCPC45ObservedFormatBoundary.
Module IMCNormalNetGeneratedEndpoints.
Module Build:=IMCPCNormalNetJointInfrastructure.IMCPCNormalNetJointInfrastructure.
Module Joint:=IMCPCHeadBankExecutionAssembly.IMCPCHeadBankExecutionAssembly.
Module D:=IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.
Module Start:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.
Module Div:=IMCWeakJointRFComponent.IMCWeakJointRFComponent.
Module Format:=IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.
Module Net:=IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module PC:=IMCOriginalPC45HeadInfrastructureAssembly.IMCOriginalPC45HeadInfrastructureAssembly.
Module GPR:=IMCGPRBankGeneratedEndpoint.IMCGPRBankGeneratedEndpoint.
Module Data:=IMCMemoryStoreDataGeneratedEndpoint.IMCMemoryStoreDataGeneratedEndpoint.
Module StoreAddress:=IMCMemoryStoreAddressGeneratedEndpoint.IMCMemoryStoreAddressGeneratedEndpoint.
Module LoadAddress:=IMCMemoryLoadAddressGeneratedEndpoint.IMCMemoryLoadAddressGeneratedEndpoint.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module C:=LoCircuit.LoCircuit.
Module B:=GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.
(* Shared execution conditions. Memory representation predicates belong to
   their individual original observations in the corollaries below. *)
Definition joint_conditions choices inputs:Prop:=
 lo_assumptions_along choices inputs /\
 (forall initial,Joint.initialize choices inputs initial ->
 D.domain choices initial(Prefix.samples inputs) /\
 Start.domain choices initial(Prefix.samples inputs) /\
 Div.div_admissible choices inputs initial /\
 Format.observed_format choices inputs initial /\
 Net.observed_first_successor_raw choices initial(Prefix.samples inputs)).
Lemma joint_domain choices inputs:
 joint_conditions choices inputs ->forall initial,Joint.initialize choices inputs initial ->
 D.domain choices initial(Prefix.samples inputs).
Proof. move=>[Along Domains]initial Init. exact(proj1(Domains initial Init)). Qed.
Lemma joint_banks choices inputs:
 joint_conditions choices inputs ->forall initial,Joint.initialize choices inputs initial ->
 IMCMemoryBankExecution.IMCMemoryBankExecution.bank_execution choices inputs initial.
Proof.
 move=>[Along Domains]initial Init.
 have[Dom[Startup[Division[Formats Boundary]]]]:=Domains initial Init.
 exact(Build.bank_execution choices inputs initial Init Along Dom Startup Division
   (Format.supplies_component_boundary choices inputs initial Formats)Boundary).
Qed.
Theorem generated_assert45 choices inputs result:
 generated_lo_run choices inputs=Some result ->joint_conditions choices inputs ->
 lo_assert_backend_wbu_checker_assert_52_45 choices(R.observation_phase inputs)(C.final_state result).
Proof.
 move=>Run[Along Domains]. apply(PC.assemble_generated_assertions choices inputs result).
 - move=>initial Init. have[_[_[_[_ Boundary]]]]:=Domains initial Init.
   exact(Build.actual_head_infrastructure choices inputs initial Boundary).
 - exact Run.
 - exact Along.
 - move=>initial Init. have[Dom[Startup[Division[Formats Boundary]]]]:=Domains initial Init.
   exact(conj Dom(conj Division(conj Formats Startup))).
Qed.
Theorem generated_gpr_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->joint_conditions choices inputs ->
 List.Forall(fun row=>B.original_assert(B.number row)choices(R.observation_phase inputs)(C.final_state result))B.rows.
Proof.
 move=>Run Conditions. exact(GPR.generated_assertions choices inputs result Run(joint_banks choices inputs Conditions)).
Qed.
Theorem generated_assert79 choices inputs result:
 generated_lo_run choices inputs=Some result ->joint_conditions choices inputs ->
 Data.observation_conditions choices inputs ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(R.observation_phase inputs)(C.final_state result).
Proof.
 move=>Run Conditions Observation. have[Along Domains]:=Conditions.
 exact(Data.generated_assert79 choices inputs result Run Along(joint_domain choices inputs Conditions)(joint_banks choices inputs Conditions)Observation).
Qed.
Theorem generated_assert80 choices inputs result:
 generated_lo_run choices inputs=Some result ->joint_conditions choices inputs ->
 StoreAddress.observation_conditions choices inputs ->
 lo_assert_backend_wbu_checker_assert_17_80 choices(R.observation_phase inputs)(C.final_state result).
Proof.
 move=>Run Conditions Observation. have[Along Domains]:=Conditions.
 exact(StoreAddress.generated_assert80 choices inputs result Run Along(joint_domain choices inputs Conditions)(joint_banks choices inputs Conditions)Observation).
Qed.
Theorem generated_assert82 choices inputs result:
 generated_lo_run choices inputs=Some result ->joint_conditions choices inputs ->
 LoadAddress.observation_conditions choices inputs ->
 lo_assert_backend_wbu_checker_assert_15_82 choices(R.observation_phase inputs)(C.final_state result).
Proof.
 move=>Run Conditions Observation. have[Along Domains]:=Conditions.
 exact(LoadAddress.generated_assert82 choices inputs result Run Along(joint_domain choices inputs Conditions)(joint_banks choices inputs Conditions)Observation).
Qed.
Definition all35_certificates :=
 (@generated_assert45,@generated_gpr_assertions,@generated_assert79,@generated_assert80,@generated_assert82).

Definition supported_run choices inputs:Prop:=
 lo_assumptions_along choices inputs /\
 (forall initial,Joint.initialize choices inputs initial ->
 D.domain choices initial(Prefix.samples inputs) /\
 Start.domain choices initial(Prefix.samples inputs) /\
 Div.div_admissible choices inputs initial /\
 Format.observed_format choices inputs initial /\
 Net.observed_first_successor_raw choices initial(Prefix.samples inputs)) /\
 Data.observation_conditions choices inputs /\
 StoreAddress.observation_conditions choices inputs /\
 LoadAddress.observation_conditions choices inputs.
Theorem generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_52_45 choices(R.observation_phase inputs)(C.final_state result) /\
 List.Forall(fun row=>B.original_assert(B.number row)choices(R.observation_phase inputs)(C.final_state result))B.rows /\
 lo_assert_backend_wbu_checker_assert_18_79 choices(R.observation_phase inputs)(C.final_state result) /\
 lo_assert_backend_wbu_checker_assert_17_80 choices(R.observation_phase inputs)(C.final_state result) /\
 lo_assert_backend_wbu_checker_assert_15_82 choices(R.observation_phase inputs)(C.final_state result).
Proof.
 move=>Run[Along[Domains[DataCondition[StoreCondition LoadCondition]]]].
 have Domain:forall initial,Joint.initialize choices inputs initial ->D.domain choices initial(Prefix.samples inputs).
 { move=>initial Init. exact(proj1(Domains initial Init)). }
 have Banks:forall initial,Joint.initialize choices inputs initial ->IMCMemoryBankExecution.IMCMemoryBankExecution.bank_execution choices inputs initial.
 { move=>initial Init. have[Dom[Startup[Division[Formats Boundary]]]]:=Domains initial Init.
   exact(Build.bank_execution choices inputs initial Init Along Dom Startup Division(Format.supplies_component_boundary choices inputs initial Formats)Boundary). }
 split.
 - apply(PC.assemble_generated_assertions choices inputs result).
   + move=>initial Init. have[_[_[_[_ Boundary]]]]:=Domains initial Init.
     exact(Build.actual_head_infrastructure choices inputs initial Boundary).
   + exact Run.
   + exact Along.
   + move=>initial Init. have[Dom[Startup[Division[Formats Boundary]]]]:=Domains initial Init.
     exact(conj Dom(conj Division(conj Formats Startup))).
 - split;first exact(GPR.generated_assertions choices inputs result Run Banks).
   split;first exact(Data.generated_assert79 choices inputs result Run Along Domain Banks DataCondition).
   split;first exact(StoreAddress.generated_assert80 choices inputs result Run Along Domain Banks StoreCondition).
   exact(LoadAddress.generated_assert82 choices inputs result Run Along Domain Banks LoadCondition).
Qed.
End IMCNormalNetGeneratedEndpoints.
