From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRPortData CSRPortWrites.
Import CSRPortData.CSRPortData CSRPortWrites.CSRPortWrites.
Module CSRPortAdvance.
Lemma advance te q p s final v d r en data gen z sync :
 control q p s -> related q p s v d r en data ->
 wire te s z (zeros 64) ->
 wire te s sync (Store.acc d s) ->
 wire te s gen (choose s en (Store.acc data s) (Store.acc v s)) ->
 Store.acc v final = norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (76030%num))
   (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T gen)) s te) ->
 Store.acc d final = norm (Store.acc v s) ->
 Store.acc r final = norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (10444%num))
   (@Eref VarOrder.T z) (@Eref VarOrder.T sync)) s te) ->
 related p (Some s) final v d r en data.
Proof.
 move=> [R [_ [P Same]]] [old [Cold [V [D Ref]]]] [Tz Z] [Ts S] [Tg G] V' D' Ref'.
 have NextV : Store.acc v final = if reset s then norm (zeros 64)
  else norm (choose s en (Store.acc data s) (Store.acc v s)).
 { rewrite V'. unfold LoCircuit.LoCircuit.value. simpl. rewrite Tg G.
   unfold reset, active. case: (is_zero (Store.acc (76030%num) s)); last reflexivity.
   rewrite !subnn !zext0. exact (twice _). }
 have NextR : Store.acc r final = if reset s then norm (zeros 64) else norm (Store.acc d s).
 { rewrite Ref' -Same. unfold LoCircuit.LoCircuit.value. simpl. rewrite Tz Ts S Z.
   unfold active. case: (is_zero (Store.acc (10444%num) s)).
   - rewrite !subnn !zext0. exact (twice _).
   - reflexivity. }
 exists (resolve (pending q en data) old).
 have Base : cold p = true -> resolve (pending q en data) old = zeros 64.
 { move=> H. by rewrite (from_cold q en data (P H)) (Cold (P H)). }
 split; first exact Base. split.
 - rewrite NextV V. cbn [pending].
   unfold issue, choose. case E: (reset s).
   + by rewrite (from_cold p en data (R E)) (Base (R E)).
   + case: (active s en); [reflexivity|exact (twice _)].
 - split; first by rewrite D' V twice.
   rewrite NextR D twice. case E: (reset s); last reflexivity.
   by rewrite (Base (R E)).
Qed.
Lemma transfer q p a b v d r en data :
 Store.acc v b = Store.acc v a -> Store.acc d b = Store.acc d a -> Store.acc r b = Store.acc r a ->
 related q p a v d r en data -> related q p b v d r en data.
Proof. move=> V D R. unfold related. by rewrite V D R. Qed.
Lemma cold_zero p s v d r en data :
 cold p = true ->
 Store.acc v s = zeros 64 /\ Store.acc d s = zeros 64 /\ Store.acc r s = zeros 64 ->
 related None p s v d r en data.
Proof.
 move=> H [V [D R]]. exists (zeros 64).
 rewrite (from_cold _ _ _ H) V D R. repeat split; reflexivity.
Qed.
End CSRPortAdvance.
