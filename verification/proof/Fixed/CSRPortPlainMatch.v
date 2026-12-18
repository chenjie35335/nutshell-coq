From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import CSRPortWritePolicy CSRPortTransaction CSRPortIssueEnable CSRPortOpcode
 CSRPortDecode CSRPortALU CSRPortData CSRPortIntent CSRPortSilent CSRPortRelaxed DUTAdd64Cone.
Module CSRPortPlainMatch.
Import CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortALU.CSRPortALU
 CSRPortIntent.CSRPortIntent CSRPortOpcode.CSRPortOpcode CSRPortSilent.CSRPortSilent
 CSRPortRelaxed.CSRPortRelaxed CSRPortTransaction.CSRPortTransaction CSRPortWritePolicy.CSRPortWritePolicy.
Definition enabled x := ~~active x 76042%num && ~~is_zero (CSRPortIssueEnable.CSRPortIssueEnable.control x).
Definition suppressed x y f v :=
 match f with
 | RS => Store.acc 45407%num y = read x v /\ Store.acc 30773%num y = zeros 64
 | RC => Store.acc 46612%num y = read x v /\ Store.acc 30773%num y = zeros 64
 | RSI => Store.acc 47823%num y = read x v /\ Store.acc 26367%num y = zeros 5
 | RCI => Store.acc 49028%num y = read x v /\ Store.acc 26367%num y = zeros 5
 | _ => False end.
Lemma noop x y f v : suppressed x y f v -> silent (read x v) (drive f y).
Proof.
 destruct f; cbn [suppressed drive op1 op2 op4 op5]; try contradiction;
 move=> [Old Zero]; unfold op1,op2,op4,op5; rewrite Old Zero; constructor.
Qed.
Definition eligible x y f v n :=
 hit y n = true ->
 enabled x = permit f y \/ (enabled x = true /\ permit f y = false /\ suppressed x y f v).
Lemma band_width a b : size (run_binop Band 1 1 a b) = 1.
Proof. unfold run_binop. by rewrite dut_fit_uint_low size_low. Qed.
Lemma control_width x : size (CSRPortIssueEnable.CSRPortIssueEnable.control x) = 1.
Proof. apply band_width. Qed.
Lemma grant f x y w n v : code w n -> fetched f y -> matched f x y ->
 size (Store.acc 19671%num y) = 12 ->
 eligible x y f v n -> corresponds (Some x) v (fun s=>port s w n) (reference y n).
Proof.
 move=> C [Live Decode] [Addr [_ [Req [_ [En _]]]]] Len Allowed.
 have E : size (Store.acc 79019%num x) = 1 by rewrite En control_width.
 have L : size (Store.acc 78898%num x) = 12 by rewrite Addr.
 rewrite (route f y n Live Decode). unfold corresponds,previous,accepted.
 have Pick := choose_port x y w n C E L Addr.
 change (port x w n = (if permit f y && hit y n then Some (drive f y) else None) \/ exists prior req, Some x = Some prior /\ port prior w n = Some req /\
  silent (read prior v) req /\ (if permit f y && hit y n then Some (drive f y) else None) = None).
 rewrite Pick Req /active En.
 case Hit:(hit y n); last by left; rewrite !andbF.
 case:(Allowed Hit)=> [Agree|[Fire [Suppress Old]]].
 - left. unfold enabled,active in Agree. by rewrite Agree.
 - right. exists x,(drive f y). split; first reflexivity. split.
   + unfold enabled,active in Fire. by rewrite Pick Req /active En Fire Hit.
   + split; first exact (noop _ _ _ _ Old). by rewrite Suppress.
Qed.
Print Assumptions grant.
End CSRPortPlainMatch.
