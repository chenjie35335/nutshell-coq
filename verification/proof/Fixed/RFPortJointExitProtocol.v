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
From NutFixed Require Import RFPortJointExitState RFPortJointExitRegister RFPortJointExitExact
 FakeCacheStateRegister XbarSourceRegister LSUWaitStable LSUResponseSilent LSUResponseTransition LSUResponsePredecessor LSUResponseStateCone.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import RFPortJointExitRun RFPortJointHitWindow RFPortJointReadHistory RFPortJointNoA
 FakeCacheCPUProtocol.
Module RFJointExitProtocol.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Theorem contract: RFJointExitRun.rules choices start inputs.
Proof.
 move=> xs rest prev i states v Split Exec Eval.
 split.
 - move=> [Ready Valid]. exact (FakeCacheCPUProtocol.FakeCacheCPUProtocol.response choices _ start xs _ _ _ _ v Init Exec Ready Valid).
 - split.
   + exact (FakeCacheCPUProtocol.FakeCacheCPUProtocol.retained choices _ start xs _ _ _ _ v Init Exec).
   + exact (RFJointHitWindow.guard choices inputs start Init Along xs (i::rest) _ _ _ _ v Split Exec).
Qed.
Theorem responses op:RFJointReadHistory.responses choices inputs start op.
Proof.
 move=> xs rest prev i states v Split Exec Eval _ _ _ Live.
 exact (RFJointExitRun.response choices _ start Init inputs contract xs rest _ _ _ v Split Exec Eval Live).
Qed.
End Prefix.
Print Assumptions contract.
Print Assumptions responses.
End RFJointExitProtocol.
