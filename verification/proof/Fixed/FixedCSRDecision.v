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
From NutFixed Require Import CheckerSnapshot FixedCSRGuards FixedCSRPermit FixedCSRImplemented
 FixedCSRSelect FixedCSRWriterBindings FixedCSRWriter FixedCSRAccess FixedCSRStateFrame.
Module FixedCSRDecision.
Import FixedCSRWriterBindings.FixedCSRWriterBindings FixedCSRWriter.FixedCSRWriter FixedCSRAccess.FixedCSRAccess.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Local Notation insufficient := (@FixedCSRPermit.FixedCSRPermit.insufficient).
Local Notation register := FixedCSRStateFrame.FixedCSRStateFrame.register.
Local Notation active := FixedCSRSelect.FixedCSRSelect.active.
Lemma listed_addr k : List.In (address k) FixedCSRImplemented.FixedCSRImplemented.plain.
Proof. destruct k;repeat (first [left;reflexivity|right]). Qed.
Definition result (s:Store.t) k :=
 let pick f x:=if issue s k f then data s (value (row k f)) else x in
 if live s 11610%num then
 pick RCI (pick RSI (pick RWI (pick RC (pick RS (pick RW (data s (register k)))))))
 else data s (register k).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp row.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem control k f : go s (stages (row k f)) = issue s k f.
Proof.
 case Eq:(Store.acc 19671%num s == value_code k).
 - exact (checked snap k f (address k) (listed_addr k) (eqP Eq)).
 have [A Size]:=FixedCSRGuards.FixedCSRGuards.address snap.
 have E:=nodes snap _ _ (compare_member k f).
 have G:=rhs _ _ _ _ _ _ _ _ _ _ E A.
 rewrite (equal12 _ _ Size (size_from_nat 12 (address k))) in G.
 change (Store.acc (compare k f) s=[::Store.acc 19671%num s == value_code k]) in G.
 rewrite Eq in G.
 rewrite /issue Eq andbF go_map layout /controls !all_cat.
 have Hit:live s (compare k f)=false by rewrite /live G.
 cbn [all]. by rewrite Hit !andbF.
Qed.
Lemma stage k f :
 data s (entry (row k f))=if issue s k f then data s (value (row k f)) else data s (previous k f).
Proof. by rewrite (selected snap k f) (control k f). Qed.
Lemma old_data k : data s (old k)=data s (register k).
Proof. rewrite /data (FixedCSRStateFrame.FixedCSRStateFrame.current snap k). by rewrite -!fit_uint_low fit_idempotent. Qed.
Theorem actual k : data s (root k) = result s k.
Proof.
 rewrite (enabled snap k) (stage k RCI). cbn [previous].
 rewrite (stage k RSI). cbn [previous]. rewrite (stage k RWI). cbn [previous].
 rewrite (stage k RC). cbn [previous]. rewrite (stage k RS). cbn [previous].
 rewrite (stage k RW). cbn [previous]. by rewrite old_data.
Qed.
Theorem denied k : insufficient s=true -> data s (root k) = data s (register k).
Proof.
 move=> Denied. rewrite actual /result.
 have Zero f:issue s k f=false by rewrite /issue Denied andbF.
 by rewrite !Zero; case:(live s _).
Qed.
Theorem missed k : (Store.acc 19671%num s == value_code k)=false ->
 data s (root k)=data s (register k).
Proof.
 move=> Miss. rewrite actual /result.
 have Zero f:issue s k f=false by rewrite /issue Miss andbF.
 by rewrite !Zero; case:(live s _).
Qed.
End Runtime.
Print Assumptions control.
Print Assumptions actual.
Print Assumptions denied.
Print Assumptions missed.
End FixedCSRDecision.
