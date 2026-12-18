From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRPortData CSRPortWrites.
Import CSRPortData.CSRPortData CSRPortWrites.CSRPortWrites.
From NutUpdated Require Import CSRPortAdvance CSRPortALU CSRPortArithmetic.
Import CSRPortALU.CSRPortALU CSRPortArithmetic.CSRPortArithmetic.
Module CSRPortSilent.
(* Register and immediate CSRRS/CSRRC with zero source are no-ops
   when the read operand comes from the same physical CSR. *)
Inductive silent (old:bits) : request -> Prop :=
 | set_reg : silent old (Slots Inactive (SetBits old (zeros 64)) Inactive Inactive Inactive Inactive)
 | clear_reg : silent old (Slots Inactive Inactive (ClearBits old (zeros 64)) Inactive Inactive Inactive)
 | set_imm : silent old (Slots Inactive Inactive Inactive Inactive (SetBits old (zeros 64)) Inactive)
 | clear_imm : silent old (Slots Inactive Inactive Inactive Inactive Inactive (ClearBits old (zeros 64))).
Lemma clear_zero x : inter (norm x) (invert (zeros 64)) = norm x.
Proof.
 have H := andB1 (norm x). rewrite width in H.
 change (norm (andB (norm x) (ones 64)) = norm x). by rewrite H twice.
Qed.
Lemma silent_data x req : silent (norm x) req -> data req = norm x.
Proof.
 move=> H. destruct H; unfold data; cbn [evaluate];
 by rewrite ?both ?left_id ?right_id ?clear_zero ?twice.
Qed.
Lemma none_same_old x : resolve None x = resolve (Some x) x.
Proof. reflexivity. Qed.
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
 move=> Zero. split; first exact (CSRPortAdvance.CSRPortAdvance.cold_zero None _ _ _ _ _ _ Logic.eq_refl Zero).
 split; move=> prev; discriminate.
Qed.
Lemma init_link s initial v d r en payload :
 linked None None s v d r en payload -> reset s = true ->
 Store.acc v initial = zeros 64 /\ Store.acc d initial = zeros 64 /\ Store.acc r initial = zeros 64 ->
 linked None (Some s) initial v d r en payload.
Proof.
 move=> [[old [Cold [V _]]] _] Reset Zero.
 split; first exact (CSRPortAdvance.CSRPortAdvance.cold_zero (Some s) _ _ _ _ _ _ Reset Zero).
 split; last by move=> prev; discriminate. move=> prev [<-].
 rewrite (proj1 (proj2 Zero)) /read V (Cold Logic.eq_refl). reflexivity.
Qed.
Lemma step te q p s final v d r en data gen z sync :
 control q p s -> linked q p s v d r en data ->
 wire te s z (zeros 64) ->
 wire te s sync (Store.acc d s) ->
 wire te s gen (choose s en (Store.acc data s) (Store.acc v s)) ->
 Store.acc v final = norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (76030%num))
   (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T gen)) s te) ->
 Store.acc d final = norm (Store.acc v s) ->
 Store.acc r final = norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (10444%num))
   (@Eref VarOrder.T z) (@Eref VarOrder.T sync)) s te) ->
 linked p (Some s) final v d r en data.
Proof.
 move=> Control [Rel [D A]] Z S G V' D' R'.
 have Next := CSRPortAdvance.CSRPortAdvance.advance te q p s final v d r en data gen z sync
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
Print Assumptions silent_data.
Print Assumptions step.
End CSRPortSilent.
