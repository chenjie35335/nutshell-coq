From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Module ScoreboardSetMaskArithmetic.

Definition onehot (rd:bits) : bits := shlB (to_nat rd) (from_nat 32 1).
Definition shifted (rd:bits) : bits := firrtl.LoCircuit.LoCircuit.fit (Fuint 63)
 (LoFirrtl.ebinop_op Bdshl (Fuint 32) (Fuint 5) (from_nat 32 1) rd).
Definition extracted (rd:bits) : bits := firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (shifted rd)).
Lemma extracted_onehot (rd:bits) : size rd = 5 -> extracted rd = onehot rd.
Proof.
 destruct rd as [|a [|b [|c [|d [|e [|f rest]]]]]];
 cbn; move=> Width; try discriminate.
 destruct a,b,c,d,e; vm_compute; reflexivity.
Qed.
Lemma fit_onehot (rd:bits) : firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (onehot rd) = onehot rd.
Proof.
 unfold onehot. unfold firrtl.LoCircuit.LoCircuit.fit.
 rewrite size_shlB size_from_nat subnn zext0.
 apply take_oversize. by rewrite size_shlB size_from_nat.
Qed.
Print Assumptions extracted_onehot.
Print Assumptions fit_onehot.
End ScoreboardSetMaskArithmetic.
