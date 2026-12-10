From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Firrtl_with_implicit_widths.
Module PCPendingFetchQueue.
Definition next39 pc:=low 39(LoFirrtl.addB_ext pc(from_nat 3 4)).
Definition entry:Type:=nat*bits.
(* Ordered pending fetch-request PCs, modulo the actual 39-bit frontend
   address width. The tag records the real request edge; associating it with
   the downstream IBF/issue owner is a separate causal transport obligation. *)
Inductive coherent:bits->seq entry->bits->Prop:=
| coherent_nil pc:coherent pc[::]pc
| coherent_cons pc tag pending frontier:
 coherent(next39 pc)pending frontier ->coherent pc((tag,pc)::pending)frontier.
Lemma push pc pending frontier tag:
 coherent pc pending frontier ->coherent pc(pending++[::(tag,frontier)])(next39 frontier).
Proof.
 move=>Chain. induction Chain as[pc|pc id pending frontier Chain IH].
 - cbn[cat]. constructor. constructor.
 - cbn[cat]. constructor. exact IH.
Qed.
Lemma pop pc tag captured pending frontier:
 coherent pc((tag,captured)::pending)frontier ->captured=pc /\coherent(next39 pc)pending frontier.
Proof. move=>Chain. inversion Chain;subst. split;[reflexivity|assumption]. Qed.
Lemma low39_advance pc:
 next39(low 39 pc)=low 39(LoFirrtl.addB_ext pc(from_nat 3 4)).
Proof.
 unfold next39. apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext(low 39 pc)(from_nat 3 4))39)
 -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext pc(from_nat 3 4))39)!LoFirrtl.to_Zpos_addB_ext
 -(@to_Zpos_mod_pow2 pc 39).
 have Nonzero:(2^39<>0)%Z.
 { vm_compute. discriminate. }
 exact(@Z.add_mod_idemp_l (to_Zpos pc)(to_Zpos(from_nat 3 4))(2^39)%Z Nonzero).
Qed.
End PCPendingFetchQueue.
