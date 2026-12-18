From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts MscratchWriteOwnerZero.
From NutUpdated Require Import CSRZero X0Logic MemoryLane.
Module MemorySource.
Import X0Logic.X0Logic MemoryLane.MemoryLane.
(* Actual EXU packet qualification and the two source vectors, upstream
   of raiseException/raiseIntr and both event delay registers. *)
Definition clean s :=
 is_zero (Store.acc 75982%num s) ||
 (~~ foldr orb false (Store.acc 78454%num s) && ~~ foldr orb false (Store.acc 78530%num s)).
Definition reduction x := @Eprim_unop VarOrder.T Uorr (ref x).
Definition gate x y := @Eprim_binop VarOrder.T Band (ref x) (ref y).
Definition union x y := @Eprim_binop VarOrder.T Bor (ref x) (ref y).
Section LocalFacts.
Variables (choices:F.invalid_choices) (phase:F.formal_phase) (te:TE.env) (s:Store.t).
Lemma reduce v x : eqn choices phase te s v (reduction x) ->
 bit te s v (foldr orb false (Store.acc x s)).
Proof.
 move=> E. have [T A] := Z.node _ _ _ _ _ _ _ E Logic.eq_refl.
 split; [exact T|exact A].
Qed.
Lemma gate_off v x y b : eqn choices phase te s v (gate x y) ->
 bit te s x b -> TE.vtyp y te = Fuint 1 ->
 (is_zero (Store.acc y s) \/ ~~ b) -> bit te s v false.
Proof.
 move=> E [Tx X] Ty Off. have [T A] := Z.node _ _ _ _ _ _ _ E Logic.eq_refl.
 unfold gate,ref in T,A. rewrite value_binary in A.
 cbn [L.type_of_fexpr] in T,A. rewrite Tx Ty in T,A.
 split; first exact T.
 change (Store.acc v s = C.fit (Fuint 1) (L.ebinop_op Band (Fuint 1) (Fuint 1)
   (Store.acc x s) (Store.acc y s))) in A.
 rewrite X in A.
 have Zero : is_zero (L.ebinop_op Band (Fuint 1) (Fuint 1) [::b] (Store.acc y s)).
 { case: Off => [Y|B].
   - exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ Y).
   - apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_left. by destruct b. }
 by rewrite A (is_zero_zeros Zero) Z.fit_zero.
Qed.
Lemma union_off v x y : eqn choices phase te s v (union x y) ->
 bit te s x false -> bit te s y false -> at_zero s v.
Proof.
 move=> E [Tx X] [Ty Y]. have [_ A] := Z.node _ _ _ _ _ _ _ E Logic.eq_refl.
 unfold union,ref in A. rewrite value_binary in A.
 cbn [L.type_of_fexpr] in A. rewrite Tx Ty in A.
 change (Store.acc v s = C.fit (Fuint 1) (L.ebinop_op Bor (Fuint 1) (Fuint 1)
   (Store.acc x s) (Store.acc y s))) in A.
 exists 1. rewrite X Y in A. exact A.
Qed.
Lemma hold_zero v reset : at_zero s v ->
 zero (C.value (@Emux VarOrder.T (ref reset) bit0 (ref v)) s te).
Proof.
 move=> V. unfold C.value,ref,bit0. simpl.
 destruct (TE.vtyp v te); try by exists 0.
 case: (~~ _); apply extend; [by exists 1|exact V].
Qed.
End LocalFacts.
End MemorySource.
