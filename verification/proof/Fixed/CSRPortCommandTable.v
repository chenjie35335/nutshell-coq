From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutFixed Require Import CSRPortOpcode CSRPortPriority.
From NutFixed Require Import CSRPortDecoderTable CSRPortCommandPriority.
Module CSRPortCommandTable.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority CSRPortDecoderTable.CSRPortDecoderTable.
Inductive command:=Call | Break | Sret | Mret | CompactBreak.
Definition address c:=match c with Call=>0|Break=>1|Sret=>258|Mret=>770|CompactBreak=>1 end.
Definition compact c:=match c with CompactBreak=>true|_=>false end.
Definition bits32 c:=from_nat 20 115 ++ from_nat 12 (address c).
Definition encoded c:=if compact c then
  (from_nat 12 2 ++ from_nat 4 9) ++ zeros 48 else bits32 c ++ zeros 32.
Definition bits_mask c:=if compact c then ones 16 ++ zeros 48 else ones 32 ++ zeros 32.
Definition matches c word:=encoded c=low 64 (andB word (bits_mask c)).
Definition data k:=match k with Kind=>from_nat 4 4|FU=>from_nat 3 3|Function=>zeros 7 end.
Lemma widths c:size (bits_mask c) = 64.
Proof. by destruct c. Qed.
Lemma tested c p k:
 CSRPortCommandPriority.CSRPortCommandPriority.evaluate (bits_mask c) (encoded c) (bottom p k) (program p k)=Some (data k).
Proof. destruct c,p,k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp program bottom positions.
Theorem classify {choices phase states state te} (snap:S.snapshot choices phase states state te) c p k:
 matches c (Store.acc (src p) (C.current_values state)) ->
 Store.acc (root (bottom p k) (program p k)) (C.current_values state)=data k.
Proof.
 move=> H.
 refine (CSRPortCommandPriority.CSRPortCommandPriority.priority (bits_mask c) (widths c)
  choices phase _ te (src p) (bottom p k) (wire snap _ _ (wires p)) (program p k) _ _ _ H (tested c p k)).
 move=> d e M. exact (S.nodes snap _ _ (member _ _ _ M)).
Qed.
Print Assumptions classify.
End CSRPortCommandTable.
