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
Module CSRPortPermission.
Import CheckerRows.CheckerRows CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode
 CSRPortData.CSRPortData CSRPortLegalBits.CSRPortLegalBits CSRPortWritePolicy.CSRPortWritePolicy.
Module Allow:=FixedCSRAllowed.FixedCSRAllowed.
Module P:=FixedCSRPermit.FixedCSRPermit.
Module I:=FixedCSRImplemented.FixedCSRImplemented.
Module G:=FixedCSRGuards.FixedCSRGuards.
Module K:=FixedCSRPresence.FixedCSRPresence.
Theorem actual {choices phase states st te}
 (snap:S.snapshot choices phase states st te) f :
 let s:=C.current_values st in
 permit f s = (~~ Allow.invalid s (mapped f) && requests_write f s).
Proof.
 move=> s.
 have L:=Allow.actual snap (mapped f).
 have Present:=K.actual snap (I.writer (mapped f)).
 have V:=P.suppress (S.nodes snap) (mapped f) (proj1 (G.regnum snap)) (proj2 (G.regnum snap)).
 have flag b:~~is_zero [::b]=b by destruct b.
 have Form:permit f s=(~~Allow.invalid s (mapped f) && requests_write f s) &&
    (Store.acc 19671%num s \in K.keys).
 { unfold s in *. destruct f;cbn [mapped P.legal I.port I.writer P.nonzero] in L,Present,V;
   unfold permit,active; rewrite L Present ?V !flag ?andbT;reflexivity. }
 rewrite Form /Allow.invalid /Allow.absent.
 case:(Store.acc 19671%num s \in K.keys);first by rewrite andbT.
 by rewrite orbT.
Qed.
Definition writable n := (from_nat 12 n \in K.keys) && (extract 11 10 (from_nat 12 n) != ones 2).
Lemma access {choices phase states st te}
 (snap:S.snapshot choices phase states st te) f n :
 let s:=C.current_values st in writable n ->
 Store.acc 19671%num s=from_nat 12 n ->
 permit f s=(~~denied s && requests_write f s).
Proof.
 move=> s /andP[Member Open] Address.
 have A:Allow.invalid s (mapped f)=denied s.
 { rewrite /Allow.invalid /Allow.absent /Allow.protected Address Member (negbTE Open).
   by rewrite andFb !orbF. }
 have E:=actual snap f.
 change (permit f s=(~~ Allow.invalid s (mapped f) && requests_write f s)) in E.
 by rewrite E A.
Qed.
Print Assumptions actual.
Print Assumptions access.
End CSRPortPermission.
