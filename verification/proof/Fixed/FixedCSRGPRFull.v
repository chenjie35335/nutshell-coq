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
From NutFixed Require Import CheckerSnapshot RFPortReference FixedCSRSelect
 FixedCSRGPRLayout FixedCSRGPR FixedCSRForeignBindings FixedCSRForeign.
Module FixedCSRGPRFull.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation active := FixedCSRSelect.FixedCSRSelect.active.
Local Notation invalid := FixedCSRGPR.FixedCSRGPR.illegal.
Local Notation csr := FixedCSRGPRLayout.FixedCSRGPRLayout.writes.
Local Notation writes := RFPortReference.ReferenceLayout.writes.
Local Notation tests := FixedCSRForeignBindings.FixedCSRForeignBindings.tests.
Local Notation gate := FixedCSRForeignBindings.FixedCSRForeignBindings.gate.
Definition remaining := drop 6 writes.
Definition control r := head 0%num (row_flags r).
Lemma split_rows : writes = csr ++ remaining.
Proof. reflexivity. Qed.
Lemma aligned : map control remaining = map gate tests.
Proof. vm_compute. reflexivity. Qed.
Lemma nonempty : all (fun r=>0<size (row_flags r)) remaining.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp remaining
 RFPortReference.ReferenceLayout.writes FixedCSRForeignBindings.FixedCSRForeignBindings.tests.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem excludes cfg f r : active s f=true -> List.In r remaining ->
 row_active cfg s r=false.
Proof.
 move=> Hit M.
 have L:=N.all_list_member _ _ _ _ nonempty M.
 have Incl:List.In (control r) (map control remaining) := List.in_map control remaining r M.
 rewrite aligned in Incl.
 have [t [Eq Mem]]:=proj1 (List.in_map_iff gate tests (control r)) Incl.
 have D:=FixedCSRForeign.FixedCSRForeign.disabled snap f t Hit Mem. rewrite Eq in D.
 unfold row_active. unfold control in D. destruct (row_flags r) as [|x xs];first discriminate.
 cbn [all head] in D |- *. by rewrite D.
Qed.
Lemma retain cfg old xs : (forall r,List.In r xs -> row_active cfg s r=false) ->
 apply_rows cfg s old xs = low 64 old.
Proof.
 elim:xs=>[|r rs IH] H;first reflexivity.
 cbn [apply_rows]. rewrite (H r ltac:(by left)).
 apply IH. move=> t M. apply H. by right.
Qed.
Theorem csr_only cfg f old : active s f=true ->
 apply_rows cfg s old writes = apply_rows cfg s old csr.
Proof.
 move=> Hit. rewrite split_rows.
 have Rest:=retain cfg old remaining (fun r M=>excludes cfg f r Hit M).
 generalize csr. elim=>[|r rs IH];first exact Rest.
 cbn [cat apply_rows]. by rewrite IH.
Qed.
Theorem unchanged cfg f old : active s f=true -> invalid s f ->
 apply_rows cfg s old writes = low 64 old.
Proof.
 move=> Hit Bad. rewrite split_rows (FixedCSRGPR.FixedCSRGPR.skip snap cfg f old remaining Hit Bad).
 exact (retain cfg old remaining (fun r M=>excludes cfg f r Hit M)).
Qed.
End Runtime.
Print Assumptions excludes.
Print Assumptions csr_only.
Print Assumptions unchanged.
End FixedCSRGPRFull.
