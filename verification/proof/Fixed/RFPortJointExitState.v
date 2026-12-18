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
 LSUResponseTransition LSUResponseStateCone LSUResponsePredecessor LSURequestCapture.
From NutFixed Require Import RFPortJointTokenLaw RFPortJointTokenEquation.
From NutFixed Require Import RFPortJointExitLaw.
Module RFJointExitState.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointExitLaw.
Definition cache s:=is_zero (Store.acc 3436%num s)=false /\ Store.acc 7196%num s=[::false;false].
Definition receives s:=Store.acc 80190%num s=[::true] /\ Store.acc 80161%num s=[::true].
Definition sent s:=Store.acc 92%num s=[::true] /\ Store.acc 3656%num s=[::true].
Definition from_cpu s:=receives s -> cache s.
Definition retained s y:=cache y ->
  is_zero (Store.acc 80175%num s)=true /\ (sent s \/ (cache s /\ ~receives s)).
Definition walk_clean s:=Store.acc 4953%num s=[::true] -> Store.acc 80464%num s=[::false].
Definition coherent s:=
 exists buf mark:bool, Store.acc 3554%num s=[::buf] /\ Store.acc 3542%num s=[::mark] /\
 tracked (cache s) buf mark (Store.acc 80458%num s).
End RFJointExitState.
