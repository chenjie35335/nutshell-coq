From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutUpdated Require Import DUTAdd64Cone CSRPortOpcode CSRPortIssueEnable CSRPortDecode.
From NutUpdated Require Import CSRPortPlainEnable.
Module CSRPortPrivCheck.
Import CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode CSRPortIssueEnable.CSRPortIssueEnable
 CSRPortPlainEnable.CSRPortPlainEnable.
Lemma band_width a b : size (run_binop Band 1 1 a b) = 1.
Proof. unfold run_binop. by rewrite dut_fit_uint_low size_low. Qed.
Lemma band_zero x : size x = 1 -> run_binop Band 1 1 x [::false] = [::false].
Proof. destruct x as [|[] [|z zs]];try discriminate;reflexivity. Qed.
Lemma blocked v op satp mode ro read : join v op satp mode [::true] ro read = [::false].
Proof.
 unfold join. rewrite (bor _ (band_width _ _)).
 change (run_binop Band 1 1
   (run_binop Band 1 1 (run_binop Band 1 1 (run_binop Band 1 1 v op)
       (run_binop Bor 1 1 satp mode)) [::true]) [::false] = [::false]).
 exact (band_zero _ (band_width _ _)).
Qed.
Lemma mode_error x y : size x = 2 -> size y = 2 -> ltB x y = true ->
 run_binop (Bcomp Blt) 2 2 x y = [::true].
Proof.
 move=> X Y E. change (C.fit (Fuint 1)
 [::ltB (zext (maxn (size x) (size y)-size x) x) (zext (maxn (size x) (size y)-size y) y)] = [::true]).
 by rewrite X Y maxnn subnn !zext0 E.
Qed.
Theorem blocked_write x :
 size (Store.acc 76646%num x) = 2 ->
 ltB (Store.acc 76646%num x) (extract 9 8 (Store.acc 78886%num x)) = true ->
 control x = [::false].
Proof.
 move=> Width Insufficient.
 have P:priv x = [::true].
 { unfold priv. apply mode_error; [exact Width | by rewrite size_extract | exact Insufficient]. }
 rewrite /control arrange P. exact (blocked _ _ _ _ _ _).
Qed.
Print Assumptions blocked_write.
End CSRPortPrivCheck.
