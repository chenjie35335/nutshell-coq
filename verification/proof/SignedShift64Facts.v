From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Module SignedShift64Facts.
Lemma fit_signed64 word:size word=64 ->LoCircuit.LoCircuit.fit(Fsint 64)word=word.
Proof.
 move=>Size. rewrite /LoCircuit.LoCircuit.fit /= Size subnn sext0.
 by rewrite -Size take_size.
Qed.
Definition native left right:=LoFirrtl.ebinop_op Bdshr(Fsint 64)(Fuint 6)(low 64 left)(low 6 right).
Definition calculate left right:=low 64(native left right).
Lemma native_size left right:size(native left right)=64.
Proof. change(size(sarB(to_nat(low 6 right))(low 64 left))=64). by rewrite size_sarB size_low. Qed.
Lemma fit_native left right:LoCircuit.LoCircuit.fit(Fsint 64)(native left right)=native left right.
Proof. exact(fit_signed64 _ (native_size _ _)). Qed.
Print Assumptions fit_native.
End SignedShift64Facts.
