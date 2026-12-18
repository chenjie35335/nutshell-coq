From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerSnapshot FixedCSRGPRLayout FixedCSRAllowed FixedCSRRequested
 FixedCSRPresence FixedCSRPermit FixedCSRSelect.
Module FixedCSRGPR.
Import FixedCSRGPRLayout.FixedCSRGPRLayout ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Local Notation active := FixedCSRSelect.FixedCSRSelect.active.
Local Notation encoding32 := FixedCSRSelect.FixedCSRSelect.literal32.
Local Notation invalid := FixedCSRAllowed.FixedCSRAllowed.invalid.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Definition illegal s f :=
 @FixedCSRPermit.FixedCSRPermit.insufficient s=true \/
 (Store.acc 19671%num s \notin FixedCSRPresence.FixedCSRPresence.keys) \/
 (extract 11 10 (Store.acc 19671%num s) = ones 2 /\ FixedCSRRequested.FixedCSRRequested.request s f=true).
Lemma invalid_access s f : illegal s f -> invalid s f=true.
Proof.
 rewrite /illegal /invalid /FixedCSRAllowed.FixedCSRAllowed.protected /FixedCSRAllowed.FixedCSRAllowed.absent.
 move=> [P|[A|[R W]]]; [by rewrite P|by rewrite A orbT|by rewrite R eqxx W !orbT].
Qed.
Lemma unique f g : encoding32 f=encoding32 g -> f=g.
Proof. destruct f,g;vm_compute;first [reflexivity|discriminate]. Qed.
Lemma flag b : ~~ is_zero [::b]=b.
Proof. by destruct b. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem guard cfg f :
 row_active cfg s (row f)=
 ((active s f && (~~ invalid s f && all (fun x=> ~~is_zero (Store.acc x s)) (other f))) &&
  (lane_index cfg == to_nat (Store.acc 19664%num s))).
Proof.
 change (((~~is_zero (Store.acc (FixedCSRSelect.FixedCSRSelect.op f) s) &&
  (~~is_zero (Store.acc (FixedCSRPermit.FixedCSRPermit.legal f) s) &&
   all (fun x=> ~~is_zero (Store.acc x s)) (other f))) &&
  (lane_index cfg == to_nat (Store.acc 19664%num s))) =
 ((active s f && (~~ invalid s f && all (fun x=> ~~is_zero (Store.acc x s)) (other f))) &&
  (lane_index cfg == to_nat (Store.acc 19664%num s)))).
 by rewrite (FixedCSRSelect.FixedCSRSelect.actual snap f)
  (FixedCSRAllowed.FixedCSRAllowed.actual snap f) !flag.
Qed.
Theorem blocked cfg f : illegal s f -> row_active cfg s (row f)=false.
Proof. move=> Ill. by rewrite guard (invalid_access _ _ Ill) /= !andbF. Qed.
Theorem disabled cfg f : active s f=true -> illegal s f ->
 forall g,row_active cfg s (row g)=false.
Proof.
 move=> Hit Bad g. case Match:(active s g).
 - have E:g=f := unique _ _ (Logic.eq_trans (eqP Match) (Logic.eq_sym (eqP Hit))).
   subst g. exact (blocked cfg f Bad).
 - by rewrite guard Match.
Qed.
Theorem skip cfg f old tail : active s f=true -> illegal s f ->
 apply_rows cfg s old (writes ++ tail)=apply_rows cfg s old tail.
Proof.
 move=> Hit Bad. have D:=disabled cfg f Hit Bad.
 unfold writes,order. cbn [map cat apply_rows]. by rewrite !D.
Qed.
Theorem insufficient cfg g : @FixedCSRPermit.FixedCSRPermit.insufficient s=true ->
 row_active cfg s (row g)=false.
Proof. move=> H. apply blocked. by left. Qed.
Theorem missing cfg g : Store.acc 19671%num s \notin FixedCSRPresence.FixedCSRPresence.keys ->
 row_active cfg s (row g)=false.
Proof. move=> H. apply blocked. right. by left. Qed.
End Runtime.
Print Assumptions guard.
Print Assumptions blocked.
Print Assumptions disabled.
Print Assumptions skip.
Print Assumptions insufficient.
Print Assumptions missing.
End FixedCSRGPR.
