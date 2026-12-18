From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutUpdated Require Import CSRPortData.
Import CSRPortData.CSRPortData.
Module CSRPortWindow.
Definition reset s := active s (76030%num).
Definition cold (p:option Store.t) := match p with None => true | Some s => reset s end.
Definition control q p s :=
 (reset s = true -> cold p = true) /\
 (p = None -> reset s = true) /\
 (cold p = true -> cold q = true) /\
 (active s (10430%num) = true -> cold p = false) /\
 active s (10444%num) = reset s.
Definition issue s (port:Store.t -> option bits) :=
 if reset s then None else port s.
Definition pending (p:option Store.t) port :=
 match p with None => None | Some s => issue s port end.
Lemma idle p port : cold p = true -> pending p port = None.
Proof. destruct p as [s|]; last reflexivity. change (reset s = true -> issue s port = None). by rewrite /issue => ->. Qed.
Definition apply_update (op:option bits) old := norm (resolve op old).
Lemma stable op x : apply_update op (norm x) = apply_update op x.
Proof. by case: op => [y|] //; exact (twice _). Qed.
(* When the physical reset value is nonzero the delayed copy can still be
   zero at the first post-reset edge. Only warm observations compare it. *)
Definition linked q p (s:Store.t) v d r port :=
 Store.acc v s = apply_update (pending p port) (apply_update (pending q port) (Store.acc r s)) /\
 Store.acc d s = norm (Store.acc d s) /\
 Store.acc r s = norm (Store.acc r s) /\
 (cold p = false -> Store.acc d s = apply_update (pending q port) (Store.acc r s)) /\
 (forall prev, p = Some prev -> reset prev = false -> Store.acc d s = read prev v) /\
 (forall prev, q = Some prev -> reset prev = false -> Store.acc r s = read prev v).
Definition compatible q v port wr :=
 pending q port = wr \/ exists prev, q = Some prev /\
 pending q port = Some (read prev v) /\ wr = None.
Lemma effective q p s v d r port wr :
 linked q p s v d r port -> compatible q v port wr ->
 apply_update wr (Store.acc r s) = apply_update (pending q port) (Store.acc r s).
Proof.
 move=> [_ [_ [R [_ [_ Anchor]]]]] [->|[prev [Q [P ->]]]]; first reflexivity.
 have Warm : reset prev = false.
 { subst q. case E:(reset prev); last reflexivity. rewrite (idle (Some prev) _ E) in P. discriminate. }
 rewrite P -(Anchor prev Q Warm). reflexivity.
Qed.
Lemma move_link q p a b v d r port :
 Store.acc v b = Store.acc v a -> Store.acc d b = Store.acc d a -> Store.acc r b = Store.acc r a ->
 linked q p a v d r port -> linked q p b v d r port.
Proof. move=> V D R. unfold linked. by rewrite V D R. Qed.
Lemma start_link s v d r port :
 Store.acc v s = zeros 64 /\ Store.acc d s = zeros 64 /\ Store.acc r s = zeros 64 ->
 linked None None s v d r port.
Proof. move=> [V [D R]]. rewrite /linked V D R. repeat split; try reflexivity; discriminate. Qed.
Lemma init_link s initial v d r port :
 linked None None s v d r port -> reset s = true ->
 Store.acc v initial = zeros 64 /\ Store.acc d initial = zeros 64 /\ Store.acc r initial = zeros 64 ->
 linked None (Some s) initial v d r port.
Proof.
 move=> _ Reset [V [D R]]. rewrite /linked V D R (idle (Some s) _ Reset).
 split; first reflexivity. split; first reflexivity. split; first reflexivity.
 split; first by cbn [cold]; rewrite Reset.
 split; last by move=> x; discriminate. move=> x [<-]. by rewrite Reset.
Qed.
Lemma transition q p s final v d r port rv wr :
 control q p s -> linked q p s v d r port -> compatible q v port wr ->
 Store.acc v final = (if reset s then norm rv else apply_update (port s) (Store.acc v s)) ->
 Store.acc d final = norm (Store.acc v s) ->
 Store.acc r final = (if reset s then norm rv else apply_update wr (Store.acc r s)) ->
 linked p (Some s) final v d r port.
Proof.
 move=> [Reset [_ [_ [_ Same]]]] Link Agree V' D' R'.
 have Eff := effective _ _ _ _ _ _ _ _ Link Agree.
 destruct Link as [V [D [R [Warm [Delay Anchor]]]]].
 rewrite Eff in R'. unfold linked. rewrite V' D' R'. cbn [pending cold]. unfold issue.
 case E: (reset s).
 - rewrite (idle p port (Reset E)).
   split; first by rewrite /apply_update /= !twice.
   split; first exact (Logic.eq_sym (twice _)).
   split; first exact (Logic.eq_sym (twice _)).
   split; first discriminate. split; first by move=> x [<-].
   move=> x P H. have C := Reset E. by rewrite P /cold H in C.
 - split; first by rewrite V.
   split; first exact (Logic.eq_sym (twice _)).
   split; first exact (Logic.eq_sym (twice _)).
   split; first by move=> _; rewrite V /apply_update twice.
   split; first by move=> x [<-].
   move=> x P H. rewrite -(Delay x P H). symmetry. apply Warm. by rewrite P.
Qed.
Lemma mux te s c x y a b : wire te s x a -> wire te s y b ->
 norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (Eref c) (Eref x) (Eref y)) s te) =
 (if active s c then norm a else norm b).
Proof.
 move=> [Tx X] [Ty Y]. unfold LoCircuit.LoCircuit.value. simpl. rewrite Tx Ty X Y.
 rewrite /active /= !zext0. case: (is_zero (Store.acc c s)); exact (twice _).
Qed.
Lemma zero_mux te s y b : wire te s y b ->
 norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (76030%num))
 (@Econst VarOrder.T (Fuint 1) [::false]) (Eref y)) s te) =
 (if reset s then norm (zeros 64) else norm b).
Proof.
 move=> [Ty Y]. unfold LoCircuit.LoCircuit.value. simpl. rewrite Ty Y.
 unfold reset,active. case: (is_zero (Store.acc (76030%num) s)); last reflexivity.
 rewrite !subnn !zext0. exact (twice _).
Qed.
Lemma narrow_mux te s x y b :
 TE.vtyp x te = Fuint 12 -> Store.acc x s = zeros 12 -> wire te s y b ->
 norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (Eref x) (Eref y)) s te) =
 (if reset s then norm (zeros 64) else norm b).
Proof.
 move=> Tx X [Ty Y]. unfold LoCircuit.LoCircuit.value. simpl. rewrite Tx Ty X Y.
 unfold reset,active. case: (is_zero (Store.acc (76030%num) s)); last reflexivity.
 rewrite !subnn !zext0. exact (twice _).
Qed.
Print Assumptions transition.
End CSRPortWindow.
