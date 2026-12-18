From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 LSUResponseRegister RFPortJointPageAlready RFPortJointPageToken
 RFPortJointTokenLaw RFPortJointTokenStep.
From NutFixed Require Import RFPortJointWalkNormal RFPortJointWalkRegisters RFPortJointExitProtocol RFPortJointClearHistory.
Module RFJointWalkFinal.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem page choices inputs start :
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 RFJointClearHistory.page_ok choices inputs start.
Proof.
 move=> Init Along.
 exact (RFJointWalkNormal.page choices inputs start Init Along
   (RFJointExitProtocol.contract choices inputs start Init Along)
   (RFJointWalkRegisters.actual choices inputs start Init)).
Qed.
Print Assumptions page.
End RFJointWalkFinal.
