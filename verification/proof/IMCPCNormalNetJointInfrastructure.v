From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCMemoryBankExecution IMCPCNormalNetJointExecution IMCPCHeadBankExecutionAssembly IMCPCNetHeadView.
Module IMCPCNormalNetJointInfrastructure.
Module Joint:=IMCPCHeadBankExecutionAssembly.IMCPCHeadBankExecutionAssembly.
Module Net:=IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Theorem actual_head_infrastructure choices inputs initial:
 Net.observed_first_successor_raw choices initial(Prefix.samples inputs) ->Joint.actual_joint_observation_infrastructure choices inputs initial.
Proof.
 move=>Boundary Init Along Domain Startup Div Formats current records Run.
 have[state[events[Ledger[Bank[Carries Last]]]]]:=IMCPCNormalNetJointExecution.IMCPCNormalNetJointExecution.actual_execution choices inputs initial Init Along Domain Startup Div Formats Boundary current records Run.
 pose head:=IMCPCSchemaHeadView.IMCPCSchemaHeadView.view_of _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state).
 exists(IMCPCNetHeadView.IMCPCNetHeadView.view_of _ _ _ _ head).
 apply IMCPCNetHeadView.IMCPCNetHeadView.compatible_from_observed_head.
 exact(IMCPCNormalNetJointExecution.IMCPCNormalNetJointExecution.observed_head_good choices inputs initial current state Init Domain Boundary Carries).
Qed.
Theorem bank_execution choices inputs initial:
 Joint.initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(Prefix.samples inputs) ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(Prefix.samples inputs) ->
 IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices inputs initial ->
 IMCWeakJointRFComponent.IMCWeakJointRFComponent.observed_canonical choices inputs initial ->
 Net.observed_first_successor_raw choices initial(Prefix.samples inputs) ->
 IMCMemoryBankExecution.IMCMemoryBankExecution.bank_execution choices inputs initial.
Proof.
 move=>Init Along Domain Startup Div Formats Boundary current records Run.
 have[state[events[Ledger[Bank[Carries Last]]]]]:=IMCPCNormalNetJointExecution.IMCPCNormalNetJointExecution.actual_execution choices inputs initial Init Along Domain Startup Div Formats Boundary current records Run.
 exact Bank.
Qed.
End IMCPCNormalNetJointInfrastructure.
