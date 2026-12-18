From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRZero.

From NutUpdated Require Import CSRPortData CSRPortALU CSRPortArithmetic CSRPortSilent CSRPortDecode.
From NutProof Require Import LoExpressionFacts.
Import CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Module CSRPortTrapLogic.
Definition reset s := active s (76030%num).
Definition cold (p:option Store.t) := match p with None => true | Some s => reset s end.
(* The synchronous trap and delegate controls take priority over the
   instruction write. The counter-enable CSR has no trap write port. *)
Definition priority s (en payload : VarOrder.T) :=
 let ordinary := choose s en (Some (Store.acc payload s)) None in
 choose s (77883%num)
  (if en == (79182%num) then choose s (77987%num) (Some (Store.acc (78009%num) s)) ordinary
  else if en == (79030%num) then choose s (77987%num) ordinary (Some (Store.acc (77997%num) s))
  else if en == (79001%num) then choose s (77987%num) (Some (Store.acc (77998%num) s)) ordinary
  else if en == (79175%num) then choose s (77987%num) ordinary (Some (Store.acc (77998%num) s))
  else ordinary) ordinary.
Definition issue s enable data : option bits :=
 if reset s then None else priority s enable data.
Lemma distribute s c a b x :
 resolve (choose s c a b) x = choose s c (resolve a x) (resolve b x).
Proof. unfold choose. by case: (active s c). Qed.
Lemma branch32 choices phase te s v c x y b old :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s v
 (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 TE.vtyp x te = Fuint 32 -> wire te s y (resolve b old) ->
 wire te s v (resolve (choose s c (Some (zext 32 (Store.acc x s))) b) old).
Proof.
 move=> Eq Tx [Ty Y]. have [T A] := CSRZero.CSRZero.node choices phase [::] te s _ _ Eq Logic.eq_refl.
 unfold LoCircuit.LoCircuit.value in A. simpl in A. rewrite Tx Ty in A.
 cbn [LoFirrtl.type_of_fexpr] in T. rewrite Tx Ty in T. split; first exact T.
 unfold choose,active. case E: (is_zero (Store.acc c s)); rewrite E in A.
 - rewrite Y in A. change (Store.acc v s = norm (zext 0 (norm (resolve b old)))) in A.
   rewrite zext0 twice in A. exact A.
 - exact A.
Qed.
Lemma binary choices phase te s v x y a b op :
 node choices phase te s v (@Eprim_binop VarOrder.T op (Eref x) (Eref y)) ->
 TE.vtyp x te = Fuint a -> TE.vtyp y te = Fuint b ->
 Store.acc v s = run_binop op a b (Store.acc x s) (Store.acc y s).
Proof.
 move=> E X Y. have [_ V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V.
 destruct op; cbn [LoFirrtl.type_of_fexpr] in V; rewrite ?X ?Y in V; exact V.
Qed.
Definition pending p enable data :=
 match p with None => None | Some s => issue s enable data end.
Definition control q p s :=
 (reset s = true -> cold p = true) /\
 (p = None -> reset s = true) /\
 (cold p = true -> cold q = true) /\ active s (10444%num) = reset s.
Definition aligns q (s:Store.t) enable data (write:option bits) :=
 pending q enable data = write.
Definition related q p (s:Store.t) v d r en data :=
 exists old, (cold q = true -> old = zeros 64) /\
 Store.acc v s = norm (resolve (pending p en data) (resolve (pending q en data) old)) /\
 Store.acc d s = norm (resolve (pending q en data) old) /\ Store.acc r s = norm old.
Lemma from_cold p en data : cold p = true -> pending p en data = None.
Proof. case: p => [s|] //=. unfold issue. by move=> ->. Qed.
Lemma advance te q p s final v d r en data gen z sync :
 control q p s -> related q p s v d r en data ->
 wire te s z (zeros 64) ->
 wire te s sync (Store.acc d s) ->
 wire te s gen (resolve (priority s en data) (Store.acc v s)) ->
 Store.acc v final = norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (76030%num))
   (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T gen)) s te) ->
 Store.acc d final = norm (Store.acc v s) ->
 Store.acc r final = norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (10444%num))
   (@Eref VarOrder.T z) (@Eref VarOrder.T sync)) s te) ->
 related p (Some s) final v d r en data.
Proof.
 move=> [R [_ [P Same]]] [old [Cold [V [D Ref]]]] [Tz Z] [Ts S] [Tg G] V' D' Ref'.
 have NextV : Store.acc v final = if reset s then norm (zeros 64)
  else norm (resolve (priority s en data) (Store.acc v s)).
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
   unfold issue. case E: (reset s).
   + by rewrite (from_cold p en data (R E)) (Base (R E)).
   + case: (priority s en data) => [x|]; [reflexivity|exact (twice _)].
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
Definition compatible q v en payload wr :=
 pending q en payload = wr \/
 exists prev, q = Some prev /\ pending q en payload = Some (read prev v) /\ wr = None.
Definition linked q p s v d r en payload :=
 related q p s v d r en payload /\
 (forall prev, p = Some prev -> Store.acc d s = read prev v) /\
 (forall prev, q = Some prev -> Store.acc r s = read prev v).
(* The combinational paths use the previous port only via pending and cold.
   A warm idle port represents the empty update without a reset condition. *)
Lemma effective q p s v d r en payload wr :
 linked q p s v d r en payload -> compatible q v en payload wr ->
 exists prior, related prior p s v d r en payload /\ aligns prior s en payload wr.
Proof.
 move=> [Rel [Delay Anchor]] [Eq|[prev [Q [Write ->]]]].
 - exists q. exact (conj Rel Eq).
 - have A := Anchor prev Q.
   destruct Rel as [old [_ [V [D R]]]].
   have Value : read prev v = norm old by rewrite -A R.
   rewrite Write Value in V,D. cbn [resolve] in D. rewrite twice in D.
   exists (Some Store.empty).
   have Idle : pending (Some Store.empty) en payload = None by reflexivity.
   split; last exact Idle.
   exists old. rewrite Idle. split; first by discriminate.
   split; last by split.
   rewrite V. case: (pending p en payload) => [x|] //=.
   exact (twice _).
Qed.
Lemma move_link q p a b v d r en payload :
 Store.acc v b = Store.acc v a -> Store.acc d b = Store.acc d a -> Store.acc r b = Store.acc r a ->
 linked q p a v d r en payload -> linked q p b v d r en payload.
Proof. move=> V D R. unfold linked, related. by rewrite V D R. Qed.
Lemma start_link s v d r en payload :
 Store.acc v s = zeros 64 /\ Store.acc d s = zeros 64 /\ Store.acc r s = zeros 64 ->
 linked None None s v d r en payload.
Proof.
 move=> Zero. split; first exact (cold_zero None _ _ _ _ _ _ Logic.eq_refl Zero).
 split; move=> prev; discriminate.
Qed.
Lemma init_link s initial v d r en payload :
 linked None None s v d r en payload -> reset s = true ->
 Store.acc v initial = zeros 64 /\ Store.acc d initial = zeros 64 /\ Store.acc r initial = zeros 64 ->
 linked None (Some s) initial v d r en payload.
Proof.
 move=> [[old [Cold [V _]]] _] Reset Zero.
 split; first exact (cold_zero (Some s) _ _ _ _ _ _ Reset Zero).
 split; last by move=> prev; discriminate. move=> prev [<-].
 rewrite (proj1 (proj2 Zero)) /read V (Cold Logic.eq_refl). reflexivity.
Qed.
Lemma step te q p s final v d r en data gen z sync :
 control q p s -> linked q p s v d r en data ->
 wire te s z (zeros 64) ->
 wire te s sync (Store.acc d s) ->
 wire te s gen (resolve (priority s en data) (Store.acc v s)) ->
 Store.acc v final = norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (76030%num))
   (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T gen)) s te) ->
 Store.acc d final = norm (Store.acc v s) ->
 Store.acc r final = norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (10444%num))
   (@Eref VarOrder.T z) (@Eref VarOrder.T sync)) s te) ->
 linked p (Some s) final v d r en data.
Proof.
 move=> Control [Rel [D A]] Z S G V' D' R'.
 have Next := advance te q p s final v d r en data gen z sync
  Control Rel Z S G V' D' R'.
 split; first exact Next. split; first by move=> prev [<-].
 move=> prev P. rewrite -(D prev P).
 destruct Control as [Reset [_ [Cold Same]]].
 destruct Rel as [old [Base [_ [Delay _]]]].
 destruct Z as [Tz Z]. destruct S as [Ts S].
 have NextR : Store.acc r final = if reset s then norm (zeros 64) else norm (Store.acc d s).
 { rewrite R' -Same. unfold LoCircuit.LoCircuit.value. simpl. rewrite Tz Ts S Z.
   unfold active. case: (is_zero (Store.acc (10444%num) s)).
   - rewrite !subnn !zext0. exact (twice _).
   - reflexivity. }
 rewrite NextR Delay twice. case E: (reset s); last reflexivity.
 by rewrite (from_cold _ _ _ (Cold (Reset E))) (Base (Cold (Reset E))).
Qed.
Print Assumptions step.
Print Assumptions step.
End CSRPortTrapLogic.
