From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMPCNormalNetJointInfrastructure OriginalGPRHeadInfrastructureAssembly OriginalPC45HeadInfrastructureAssembly.
Module OriginalPCAndGPRNormalNetConditional.
Module Old:=OriginalGPRHeadInfrastructureAssembly.OriginalGPRHeadInfrastructureAssembly.
Module Joint:=IMPCHeadBankExecutionAssembly.IMPCHeadBankExecutionAssembly.
Module Net:=IMPCObservedNormalNetSuccessorBoundary.IMPCObservedNormalNetSuccessorBoundary.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module B:=GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.
(* Explicit conditional acceptance boundary. Existing IM/no-exception,
   startup, observed DIV and format domains are retained. The additional
   condition refers only to actual observed first-successor raw events.
   No joint invariant, reference-PC equality or all-run RF fact is a premise. *)
Definition supported_run choices inputs:Prop:=
 Old.supported_run choices inputs /\
 forall initial,Joint.initialize choices inputs initial ->Net.observed_first_successor_raw choices initial(Prefix.samples inputs).
Theorem generated_original_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_52_45 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result) /\
 List.Forall(fun row=>B.original_assert(B.number row)choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result))B.rows.
Proof.
 move=>Run Along[OldSupport NetSupport].
 have Infrastructure:forall initial,Joint.initialize choices inputs initial ->Joint.actual_joint_observation_infrastructure choices inputs initial.
 { move=>initial Init. exact(IMPCNormalNetJointInfrastructure.IMPCNormalNetJointInfrastructure.actual_head_infrastructure choices inputs initial(NetSupport initial Init)). }
 split.
 - exact(OriginalPC45HeadInfrastructureAssembly.OriginalPC45HeadInfrastructureAssembly.assemble_generated_assertions choices inputs result Infrastructure Run Along OldSupport).
 - exact(Old.assemble_generated_assertions choices inputs result Infrastructure Run Along OldSupport).
Qed.
Print Assumptions generated_original_assertions.
End OriginalPCAndGPRNormalNetConditional.
