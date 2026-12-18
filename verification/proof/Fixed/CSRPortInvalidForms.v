From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import CheckerRows CheckerSnapshot CSRPortOpcode CSRPortDecode CSRPortData
 CSRPortWritePolicy FixedCSRCommon FixedCSRGuards FixedCSRPermit FixedCSRImplemented FixedCSRAllowed.
From NutFixed Require Import CSRPortLegalBits FixedCSRPresence.
Module CSRPortInvalidForms.
Import CheckerRows.CheckerRows CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode
 CSRPortData.CSRPortData CSRPortLegalBits.CSRPortLegalBits.
Definition gate s g := active s (FixedCSRPermit.FixedCSRPermit.legal (mapped g)).
Definition disabled (s:Store.t) := forall g, group g (opcode (Store.acc 19145%num s)) && gate s g = false.
Lemma unique a b : same a b = true -> a=b.
Proof. destruct a,b;first [reflexivity|discriminate]. Qed.
Theorem actual {choices phase states st te}
 (snap:S.snapshot choices phase states st te) f :
 let s:=C.current_values st in
 opcode (Store.acc 19145%num s) = literal32 f -> FixedCSRAllowed.FixedCSRAllowed.invalid s (mapped f) -> disabled s.
Proof.
 move=> s Code Bad g. rewrite Code onehot.
 case H:(same g f);last reflexivity. rewrite (unique _ _ H).
 have G:=FixedCSRAllowed.FixedCSRAllowed.disabled snap (mapped f) Bad.
 unfold gate, active, s. by rewrite G.
Qed.
Lemma skip {A:Type} s (D:disabled s) g (a b:A) :
 (if group g (opcode (Store.acc 19145%num s)) then if gate s g then a else b else b) = b.
Proof.
 move:(D g). case:(group g (opcode (Store.acc 19145%num s)));case:(gate s g);first discriminate.
 all: reflexivity.
Qed.
Print Assumptions actual.
Print Assumptions skip.
End CSRPortInvalidForms.
