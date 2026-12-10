From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCNormalNetJointExecution IMPCHeadBankExecutionAssembly IMPCNetHeadView IMPCNetBankExecutionAssembly.
Module IMPCNormalNetJointInfrastructure.
Module Joint:=IMPCHeadBankExecutionAssembly.IMPCHeadBankExecutionAssembly.
Module Net:=IMPCObservedNormalNetSuccessorBoundary.IMPCObservedNormalNetSuccessorBoundary.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Theorem actual_head_infrastructure choices inputs initial:
 Net.observed_first_successor_raw choices initial(Prefix.samples inputs) ->Joint.actual_joint_observation_infrastructure choices inputs initial.
Proof.
 move=>Boundary Init Along Domain Startup Div Formats current records Run.
 have[state[events[Ledger[Bank[Carries Last]]]]]:=IMPCNormalNetJointExecution.IMPCNormalNetJointExecution.actual_execution choices inputs initial Init Along Domain Startup Div Formats Boundary current records Run.
 pose head:=IMPCSchemaHeadView.IMPCSchemaHeadView.view_of _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state).
 exists(IMPCNetHeadView.IMPCNetHeadView.view_of _ _ _ _ head).
 apply IMPCNetHeadView.IMPCNetHeadView.compatible_from_observed_head.
 exact(IMPCNormalNetJointExecution.IMPCNormalNetJointExecution.observed_head_good choices inputs initial current state Init Domain Boundary Carries).
Qed.
Theorem actual_net_infrastructure choices inputs initial:
 Net.observed_first_successor_raw choices initial(Prefix.samples inputs) ->IMPCNetBankExecutionAssembly.IMPCNetBankExecutionAssembly.actual_joint_observation_infrastructure choices inputs initial.
Proof.
 move=>Boundary Init Along Domain Startup Div Formats current records Run.
 have[state[events[Ledger[Bank[Carries Last]]]]]:=IMPCNormalNetJointExecution.IMPCNormalNetJointExecution.actual_execution choices inputs initial Init Along Domain Startup Div Formats Boundary current records Run.
 exists(IMPCSchemaHeadView.IMPCSchemaHeadView.view_of _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state)).
 exact(IMPCNormalNetJointExecution.IMPCNormalNetJointExecution.observed_head_good choices inputs initial current state Init Domain Boundary Carries).
Qed.
Print Assumptions actual_net_infrastructure.
Print Assumptions actual_head_infrastructure.
End IMPCNormalNetJointInfrastructure.
