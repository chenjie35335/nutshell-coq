From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortOpcode CSRPortPriority.
From NutUpdated Require Import CSRPortInverse CSRPortDecoderTable CSRPortDecoderOverride.
Module CSRPortInverseTable.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority CSRPortDecoderTable.CSRPortDecoderTable.
Lemma pair p : CSRPortInverse.CSRPortInverse.checked
 (bottom p FU) (bottom p Function) (program p FU) (program p Function).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma width7 p : width (bottom p Function) (program p Function) = 7.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma unit_at p : root (bottom p FU) (program p FU) = CSRPortDecoderOverride.CSRPortDecoderOverride.ubase p.
Proof. by destruct p. Qed.
Lemma function_at p : root (bottom p Function) (program p Function) = CSRPortDecoderOverride.CSRPortDecoderOverride.fbase p.
Proof. by destruct p. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp program bottom.
Theorem invert {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 let s:=C.current_values state in
 low 3 (Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.ubase p) s) = from_nat 3 3 ->
 Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.fbase p) s <> zeros 7 ->
 CSRPortInverse.CSRPortInverse.decoded (Store.acc (src p) s).
Proof.
 move=> s U F.
 have E k:equations choices phase s te (src p) (bottom p k) (program p k).
 { move=> d e M. exact (S.nodes snap _ _ (member _ _ _ M)). }
 apply (CSRPortInverse.CSRPortInverse.reverse choices phase s te (src p)
   (wire snap _ _ (wires p)) _ _ _ _ (E FU) (E Function) (pair p)).
 rewrite /CSRPortInverse.CSRPortInverse.wins unit_at function_at width7 U eqxx.
 apply/negP=> /eqP Eq. exact (F Eq).
Qed.
Print Assumptions invert.
End CSRPortInverseTable.
