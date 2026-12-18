From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import DUTAdd64Cone CSRPortOpcode CSRPortIssueEnable CSRPortDecode.
From NutFixed Require Import CSRPortALU CSRPortPlainEnable.
Module CSRPortTargetEnable.
Import CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode CSRPortIssueEnable.CSRPortIssueEnable
 CSRPortPlainEnable.CSRPortPlainEnable CSRPortALU.CSRPortALU.
Definition writable_mode s f y n :=
 n = 384 -> mode s (data (CSRPortOpcode.CSRPortOpcode.drive f y)) = [::true].
Lemma satp s f :
 issued s -> privileged s 384 ->
 Store.acc 8367%num s = from_nat 3 3 ->
 Store.acc 76037%num s = from_nat 7 (f3 f) ->
 Store.acc 78898%num s = from_nat 12 384 ->
 mode s (data (ex_request s)) = [::true] ->
 control s = [::true].
Proof.
 move=> [V [Flush _]] [Len M] Unit Op Addr Mode.
 have A:valid s = [::true] by rewrite /valid Unit V Flush.
 have B:op s = [::true] by rewrite /op Op;destruct f.
 have D:nonsatp s = [::false] by rewrite /nonsatp Addr.
 have P:priv s = [::false].
 { unfold priv. rewrite Addr. apply mode_check; [exact Len|by rewrite size_extract|exact M]. }
 have R:ro s = [::false] by rewrite /ro Addr.
 have Eq:join [::true] [::true] [::false] [::true] [::false] [::false] (read_only s) =
        join [::true] [::true] [::true] [::true] [::false] [::false] (read_only s) by reflexivity.
 rewrite /control arrange A B D P R Mode Eq. apply on.
 - reflexivity.
 - exact ( let n79240 := run_binop (Bcomp Beq) 7 2 (Store.acc (76037%num) s) (literal 2 (from_nat 2 2)) in
 let n79239 := run_binop (Bcomp Beq) 7 3 (Store.acc (76037%num) s) (literal 3 (from_nat 3 6)) in
 let n79238 := run_binop Bor 1 1 n79240 n79239 in
 let n79237 := run_binop (Bcomp Beq) 64 1 (Store.acc (76039%num) s) (literal 1 (from_nat 1 0)) in
 let just_read := run_binop Band 1 1 n79238 n79237 in
eq_width just_read (literal 1 (from_nat 1 0))).
Qed.
Print Assumptions satp.
End CSRPortTargetEnable.
