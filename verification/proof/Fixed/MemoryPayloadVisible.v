From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import TLBPageAddressShape.
From NutFixed Require Import MemoryPayloadSelect.
Module MemoryPayloadVisible.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryPayloadSelect.
Local Notation node:=LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation.
Local Notation ref:=(@Eref VarOrder.T).
Definition lit b:=@Econst VarOrder.T (Fuint 1) [::b].
Definition pulse te s e (P:Prop):=
 LoFirrtl.type_of_fexpr e te=Fuint 1 /\ exists b:bool, C.value e s te=[::b] /\ (b=true->P).
Definition nz s c:=is_zero (Store.acc c s)=false.
Definition enabled (s:Store.t) (g:option VarOrder.T):=match g with None=>True|Some c=>nz s c end.
Definition owns (rows:seq (VarOrder.T*VarOrder.T)) s a:=
 exists addr tag,a=Some addr /\ List.In (addr,tag) rows /\ nz s tag.
Definition tag rows s te v g a:=pulse te s (ref v) (enabled s g->owns rows s a).
Section Runtime.
Context (choices:F.invalid_choices) (phase:F.formal_phase) (path:C.path) (te:TE.env) (s:Store.t).
Lemma fixed b (P:Prop): (b=true->P) -> pulse te s (lit b) P.
Proof. move=> H. split;first reflexivity. exists b. exact (conj Logic.eq_refl H). Qed.
Lemma carry v z P:
 node choices phase path te s v (ref z) -> pulse te s (ref z) P -> pulse te s (ref v) P.
Proof.
 move=> Eq [T [b [B Goal]]]. have [Ty V]:=node_legacy _ _ _ _ _ _ _ Eq Logic.eq_refl.
 rewrite T in Ty V. split;first exact Ty. exists b. split;last exact Goal.
 by rewrite value_ref V B (fit_at_width 1 [::b] Logic.eq_refl).
Qed.
Lemma merge v c l r (P Q A:Prop):
 node choices phase path te s v (@Emux VarOrder.T (ref c) l r) ->
 LoFormalExpr.LoFormalExpr.invalid_free (@Emux VarOrder.T (ref c) l r)=true ->
 pulse te s l P ->pulse te s r Q ->
 (nz s c->P->A) -> (is_zero (Store.acc c s)=true->Q->A) ->
 pulse te s (ref v) A.
Proof.
 move=> Eq Free [T [b [B L]]] [U [d [D R]]] Yes No.
 have [Ty V]:=node_legacy _ _ _ _ _ _ _ Eq Free.
 rewrite value_mux value_ref B D in V.
 change (TE.vtyp v te=LoFirrtl.type_of_fexpr (@Emux VarOrder.T (ref c) l r) te) in Ty.
 cbn [LoFirrtl.type_of_fexpr] in Ty,V. rewrite T U in Ty V.
 split;first exact Ty. case E:(is_zero (Store.acc c s)) in V.
 - exists d. split;first by rewrite value_ref V.
   move=> True0. exact (No E (R True0)).
 exists b. split; first by rewrite value_ref V.
 move=> True0. exact (Yes E (L True0)).
Qed.
Lemma silent v rows:
 node choices phase path te s v (lit false) -> tag rows s te v None None.
Proof.
 move=> Eq. have [T V]:=node_legacy _ _ _ _ _ _ _ Eq Logic.eq_refl.
 split;first exact T. exists false. split;first exact V. discriminate.
Qed.
Lemma extend v c left right rows g a b :
 node choices phase path te s v (@Emux VarOrder.T (ref c) (ref left) (ref right)) ->
 tag rows s te left g a -> tag rows s te right None b ->
 tag rows s te v g (pick s c a b).
Proof.
 move=> Eq L R. refine (merge _ _ _ _ _ _ _ Eq Logic.eq_refl L R _ _).
 - move=> E H G. unfold nz in E. rewrite /pick E. exact (H G).
 move=> E H _. rewrite /pick E. exact (H I).
Qed.
Lemma close v c left right rows a b :
 node choices phase path te s v (@Emux VarOrder.T (ref c) (ref left) (ref right)) ->
 tag rows s te left (Some c) a -> tag rows s te right None b ->
 tag rows s te v None (pick s c a b).
Proof.
 move=> Eq L R. refine (merge _ _ _ _ _ _ _ Eq Logic.eq_refl L R _ _).
 - move=> E H _. unfold nz in E. rewrite /pick E. exact (H E).
 move=> E H _. rewrite /pick E. exact (H I).
Qed.
Lemma mark v c right rows addr gate a b:
 node choices phase path te s v (@Emux VarOrder.T (ref c) (lit true) (ref right)) ->
 List.In (addr,gate) rows -> (nz s c->a=Some addr) -> tag rows s te right None b ->
 tag rows s te v (Some gate) (pick s c a b).
Proof.
 move=> Eq In On R.
 refine (merge _ _ _ _ _ _ _ Eq Logic.eq_refl (fixed true True (fun _=>I)) R _ _).
 - move=> E _ Hit. exists addr,gate. split;last exact (conj In Hit).
   have Y:=On E. unfold nz in E. by rewrite /pick E.
 move=> E H _. rewrite /pick E. exact (H I).
Qed.
Lemma high v c left (P:Prop):
 node choices phase path te s v (@Emux VarOrder.T (ref c) (ref left) (lit false)) ->
 pulse te s (ref left) P -> pulse te s (ref v) (nz s c /\ P).
Proof.
 move=> Eq A. refine (merge _ _ _ _ _ _ _ Eq Logic.eq_refl A
   (fixed false (false=true) (fun H=>H)) _ _).
 - exact (fun E D=>conj E D).
 move=> _ H;discriminate.
Qed.
Lemma low_step v c right (P:Prop):
 node choices phase path te s v (@Emux VarOrder.T (ref c) (lit false) (ref right)) ->
 pulse te s (ref right) P -> pulse te s (ref v) (is_zero (Store.acc c s)=true /\ P).
Proof.
 move=> Eq A. refine (merge _ _ _ _ _ _ _ Eq Logic.eq_refl
   (fixed false (false=true) (fun H=>H)) A _ _).
 - move=> _ H;discriminate.
 exact (fun E D=>conj E D).
Qed.
Lemma low_last v c:
 node choices phase path te s v (@Emux VarOrder.T (ref c) (lit false) (lit true)) ->
 pulse te s (ref v) (is_zero (Store.acc c s)=true).
Proof.
 move=> Eq. refine (merge _ _ _ _ _ _ _ Eq Logic.eq_refl
   (fixed false (false=true) (fun H=>H)) (fixed true True (fun _=>I)) _ _).
 - move=> _ H;discriminate.
 exact (fun E _=>E).
Qed.
End Runtime.
Lemma fire te s c P: pulse te s (ref c) P -> nz s c -> P.
Proof.
 move=> [_ [b [B H]]] E. apply H. rewrite value_ref in B. unfold nz in E.
 rewrite B in E. by destruct b.
Qed.
Definition audit:=(@high,@low_step,@low_last,@extend,@close,@carry,@mark,@silent,@fire).
Print Assumptions audit.
End MemoryPayloadVisible.
