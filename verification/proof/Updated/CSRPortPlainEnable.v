From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutUpdated Require Import DUTAdd64Cone CSRPortOpcode CSRPortIssueEnable CSRPortDecode.
Module CSRPortPlainEnable.
Import CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode CSRPortIssueEnable.CSRPortIssueEnable.
Definition issued (s:Store.t) := Store.acc 8409%num s = [::true] /\ Store.acc 8351%num s = [::false] /\
 Store.acc 76030%num s = [::false].
Definition privileged (s:Store.t) n := size (Store.acc 76646%num s) = 2 /\
 ltB (Store.acc 76646%num s) (extract 9 8 (from_nat 12 n)) = false.
Definition ordinary n :=
 (run_binop (Bcomp Bneq) 12 9 (from_nat 12 n) (literal 9 (from_nat 9 384)) == [::true]) &&
 (extract 11 10 (from_nat 12 n) == zeros 2).
Definition join valid op nonsatp mode priv ro read :=
 let pre := run_binop Band 1 1 valid op in
 let enabled := run_binop Band 1 1 pre (run_binop Bor 1 1 nonsatp mode) in
 let wen := run_binop Band 1 1 enabled [::true] in
 let illegal := run_binop Band 1 1 (run_binop Band 1 1 wen ro) read in
 let error := run_binop Bor 1 1 priv illegal in
 run_binop Band 1 1 wen (run_binop (Bcomp Beq) 1 1 error [::false]).
Lemma bor x : size x = 1 -> run_binop Bor 1 1 [::true] x = [::true].
Proof. destruct x as [|a [|b t]];try discriminate. by destruct a. Qed.
Lemma band x : size x = 1 -> run_binop Band 1 1 [::false] x = [::false].
Proof. destruct x as [|a [|b t]];try discriminate. by destruct a. Qed.
Lemma on mode read : size mode = 1 -> size read = 1 -> join [::true] [::true] [::true] mode [::false] [::false] read = [::true].
Proof.
 move=> M R. unfold join. rewrite (bor mode M).
 change (run_binop Band 1 1 [::true] (run_binop (Bcomp Beq) 1 1
  (run_binop Bor 1 1 [::false] (run_binop Band 1 1 [::false] read)) [::false]) = [::true]).
 by rewrite (band read R).
Qed.
Definition valid (s:Store.t) :=
 let n76500 := run_binop (Bcomp Beq) 3 2 (Store.acc (8367%num) s) (literal 2 (from_nat 2 3)) in
 let n76499 := run_binop Band 1 1 n76500 (Store.acc (8409%num) s) in
 let n76498 := run_binop (Bcomp Beq) 1 1 (Store.acc (8351%num) s) (literal 1 (from_nat 1 0)) in
 let n76474 := run_binop Band 1 1 n76499 n76498 in
 let n76028 := C.fit (Fuint 1) n76474 in
 let valid := C.fit (Fuint 1) n76028 in
 valid.
Definition op (s:Store.t) :=
 let n79248 := run_binop (Bcomp Bneq) 7 1 (Store.acc (76025%num) s) (literal 1 (from_nat 1 0)) in
 n79248.
Definition nonsatp (s:Store.t) :=
 let n79247 := run_binop (Bcomp Bneq) 12 9 (Store.acc (78886%num) s) (literal 9 (from_nat 9 384)) in
 n79247.
Definition mode (s:Store.t) (word:bits) :=
 let n79256 := C.fit (Fuint 64) word in
 let n79255 := extract 63 60 n79256 in
 let n79254 := C.fit (Fuint 4) n79255 in
 let n79250 := run_binop (Bcomp Beq) 4 1 n79254 (literal 1 (from_nat 1 0)) in
 let n79253 := C.fit (Fuint 64) word in
 let n79252 := extract 63 60 n79253 in
 let n79251 := C.fit (Fuint 4) n79252 in
 let n79249 := run_binop (Bcomp Beq) 4 4 n79251 (literal 4 (from_nat 4 8)) in
 let legal_satp_mode := run_binop Bor 1 1 n79250 n79249 in
 legal_satp_mode.
Definition priv (s:Store.t) :=
 let n79241 := extract 9 8 (Store.acc (78886%num) s) in
 let illegal_mode := run_binop (Bcomp Blt) 2 2 (Store.acc (76646%num) s) n79241 in
 illegal_mode.
Definition ro (s:Store.t) :=
 let n79236 := extract 11 10 (Store.acc (78886%num) s) in
 let n79235 := run_binop (Bcomp Beq) 2 2 n79236 (literal 2 (from_nat 2 3)) in
 n79235.
Definition read_only (s:Store.t) :=
 let n79240 := run_binop (Bcomp Beq) 7 2 (Store.acc (76025%num) s) (literal 2 (from_nat 2 2)) in
 let n79239 := run_binop (Bcomp Beq) 7 3 (Store.acc (76025%num) s) (literal 3 (from_nat 3 6)) in
 let n79238 := run_binop Bor 1 1 n79240 n79239 in
 let n79237 := run_binop (Bcomp Beq) 64 1 (Store.acc (76027%num) s) (literal 1 (from_nat 1 0)) in
 let just_read := run_binop Band 1 1 n79238 n79237 in
 let n79232 := run_binop (Bcomp Beq) 1 1 just_read (literal 1 (from_nat 1 0)) in
 n79232.
Lemma arrange s word : decoded_write s word =
 join (valid s) (op s) (nonsatp s) (mode s word) (priv s) (ro s) (read_only s).
Proof. reflexivity. Qed.
Lemma mode_check x y : size x = 2 -> size y = 2 -> ltB x y = false ->
 run_binop (Bcomp Blt) 2 2 x y = [::false].
Proof.
 move=> X Y E. change (C.fit (Fuint 1)
 [::ltB (zext (maxn (size x) (size y)-size x) x) (zext (maxn (size x) (size y)-size y) y)] = [::false]).
 by rewrite X Y maxnn subnn !zext0 E.
Qed.
Lemma or_width a b : size (run_binop Bor 1 1 a b) = 1.
Proof. unfold run_binop. by rewrite dut_fit_uint_low size_low. Qed.
Lemma eq_width a b : size (run_binop (Bcomp Beq) 1 1 a b) = 1.
Proof. unfold run_binop. by rewrite dut_fit_uint_low size_low. Qed.
Lemma legal s n f :
 issued s -> privileged s n -> ordinary n ->
 Store.acc 8367%num s = from_nat 3 3 ->
 Store.acc 76025%num s = from_nat 7 (f3 f) ->
 Store.acc 78886%num s = from_nat 12 n ->
 control s = [::true].
Proof.
 move=> [V [Flush _]] [Len M] /andP[/eqP Satp /eqP Top] Unit Op Addr.
 have A:valid s = [::true] by rewrite /valid Unit V Flush.
 have B:op s = [::true] by rewrite /op Op;destruct f.
 have D:nonsatp s = [::true] by rewrite /nonsatp Addr.
 have P:priv s = [::false].
 { unfold priv. rewrite Addr. apply mode_check; [exact Len|by rewrite size_extract|exact M]. }
 have R:ro s = [::false] by rewrite /ro Addr Top.
 rewrite /control arrange A B D P R. apply on.
 - apply or_width.
 - exact ( let n79240 := run_binop (Bcomp Beq) 7 2 (Store.acc (76025%num) s) (literal 2 (from_nat 2 2)) in
 let n79239 := run_binop (Bcomp Beq) 7 3 (Store.acc (76025%num) s) (literal 3 (from_nat 3 6)) in
 let n79238 := run_binop Bor 1 1 n79240 n79239 in
 let n79237 := run_binop (Bcomp Beq) 64 1 (Store.acc (76027%num) s) (literal 1 (from_nat 1 0)) in
 let just_read := run_binop Band 1 1 n79238 n79237 in
eq_width just_read (literal 1 (from_nat 1 0))).
Qed.
Print Assumptions legal.
End CSRPortPlainEnable.
