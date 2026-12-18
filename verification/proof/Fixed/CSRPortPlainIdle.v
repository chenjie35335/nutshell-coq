From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import CSRPortWritePolicy CSRPortTransaction CSRPortIssueEnable CSRPortOpcode
 CSRPortDecode CSRPortALU CSRPortData CSRPortIntent CSRPortSilent CSRPortRelaxed CSRPortRequestsPlain DUTAdd64Cone.
From NutFixed Require Import CSRPortActivity.
From NutFixed Require Import CheckerRows CSRPortPlainOther.
Module CSRPortPlainIdle.
Import CheckerRows.CheckerRows CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData
 CSRPortOpcode.CSRPortOpcode CSRPortTransaction.CSRPortTransaction CSRPortPlainOther.CSRPortPlainOther.
Lemma gate w n x : size x = 32 ->
 testL 32 w (from_nat w n) x = true -> w <= 32 ->
 x = zext (32-w) (from_nat w n).
Proof.
 move=> X. rewrite /testL /literal size_from_nat subnn zext0.
 set a:=from_nat w n. have A:size a = w by rewrite /a size_from_nat.
 change (~~is_zero (C.fit (Fuint 1)
 [::zext (maxn (size a) (size x)-size a) a == zext (maxn (size a) (size x)-size x) x]) = true -> w <= 32 -> x = zext (32-w) a).
 move=> Guard B. move: Guard. rewrite X A (maxn_idPr B) subnn zext0. case Eq:(_ == _);last discriminate.
 move=>_. exact (Logic.eq_sym (eqP Eq)).
Qed.
Lemma code f x : group f (opcode x) = true -> opcode x = literal32 f.
Proof.
 have W:size (opcode x) = 32 by rewrite /opcode /run_binop dut_fit_uint_low size_low.
 destruct f;cbn [group];move=> H;rewrite (gate _ _ _ W H Logic.eq_refl);vm_compute;reflexivity.
Qed.
Definition forms := [::RW; RS; RC; RWI; RSI; RCI].
Lemma classify y : unrelated y \/ exists f, fetched f y.
Proof.
 case V:(active y 11610%num);last by left;left.
 case E:(has (fun f=>group f (opcode (Store.acc 19145%num y))) forms).
 - right. move: E. generalize forms. elim=> [|f fs IH] //=.
   move/orP=>[G|H];last exact (IH H). exists f. exact (conj V (code _ _ G)).
 - left. right. move=> f.
   have Mem:List.In f forms by destruct f;unfold forms;repeat (first [by left|right]).
   move:Mem E. generalize forms. elim=> [|g gs IH]; first by case.
   move=> [Eq|H] /= /Bool.orb_false_iff [N Rest].
   + subst g. exact N.
   + exact (IH H Rest).
Qed.
Definition candidate (s:Store.t) :=
 let n76500 := run_binop (Bcomp Beq) 3 2 (Store.acc (8367%num) s) (literal 2 (from_nat 2 3)) in
 let n76499 := run_binop Band 1 1 n76500 (Store.acc (8409%num) s) in
 let n76498 := run_binop (Bcomp Beq) 1 1 (Store.acc (8351%num) s) (literal 1 (from_nat 1 0)) in
 let n76474 := run_binop Band 1 1 n76499 n76498 in
 let n76028 := C.fit (Fuint 1) n76474 in
 let valid := C.fit (Fuint 1) n76028 in
 let n79248 := run_binop (Bcomp Bneq) 7 1 (Store.acc (76037%num) s) (literal 1 (from_nat 1 0)) in
 run_binop Band 1 1 valid n79248.
Lemma upstream s word :
 is_zero (candidate s) = true ->
 is_zero (CSRPortIssueEnable.CSRPortIssueEnable.decoded_write s word) = true.
Proof.
 move=> Quiet. apply CSRPortActivity.CSRPortActivity.disabled.
 apply CSRPortActivity.CSRPortActivity.disabled.
 apply CSRPortActivity.CSRPortActivity.disabled. exact Quiet.
Qed.
Lemma idle {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let x:=C.current_values state in
 active x 76042%num = true \/ is_zero (candidate x) = true -> disabled (Some x).
Proof.
 move=> x [R|N];first by left. right. unfold x.
 rewrite (proj1 (CSRPortIssueEnable.CSRPortIssueEnable.strobes snap)). exact (upstream _ _ N).
Qed.
Print Assumptions classify.
Print Assumptions idle.
End CSRPortPlainIdle.
