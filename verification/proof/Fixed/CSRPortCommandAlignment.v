From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortDecode CSRPortReturnBoundary CSRPortReturnActive CSRPortCommandTable.
Module CSRPortCommandAlignment.
Import CSRPortDecode.CSRPortDecode CSRPortReturnBoundary.CSRPortReturnBoundary
 CSRPortReturnActive.CSRPortReturnActive CSRPortCommandTable.CSRPortCommandTable.
Definition instruction x y :=
 if machine y then
  ready x=true /\ Store.acc 78898%num x = from_nat 12 770
 else if supervisor y then
  ready x=true /\ Store.acc 78898%num x = from_nat 12 258
 else ready x=true ->
  testR 12 2 (from_nat 2 2) (Store.acc 78898%num x)=false /\
  testR 12 9 (from_nat 9 258) (Store.acc 78898%num x)=false /\
  testR 12 10 (from_nat 10 770) (Store.acc 78898%num x)=false.
Lemma align x y word :
 machine y=(bits32 Mret==word) ->
 supervisor y=(bits32 Sret==word) ->
 (forall c, compact c=false -> word=bits32 c ->
  ready x=true /\ Store.acc 78898%num x=from_nat 12 (address c)) ->
 (ready x=true -> exists c,compact c=false /\ word=bits32 c) ->
 instruction x y.
Proof.
 move=> M S Go Back. rewrite /instruction M S.
 case M0:(bits32 Mret==word);first exact (Go Mret Logic.eq_refl (Logic.eq_sym (eqP M0))).
 case S0:(bits32 Sret==word);first exact (Go Sret Logic.eq_refl (Logic.eq_sym (eqP S0))).
 move=> Ready. have [c [Wide Eq]]:=Back Ready.
 have [_ A]:=Go c Wide Eq. rewrite A. rewrite Eq in M0. rewrite Eq in S0.
 destruct c.
 - by split;[|split].
 - by split;[|split].
 - by rewrite eqxx in S0.
 - by rewrite eqxx in M0.
 - discriminate.
Qed.
Print Assumptions align.
End CSRPortCommandAlignment.
