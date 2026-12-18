From Coq Require Import List ZArith FMapPositive.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutProof Require Import LoRootInstances.

(* Index key membership by the binary representation of each signal.
   The map is only used in certificates. The semantic evaluator continues
   to use the generated statement list and its own pending filter. *)
Module KeyTrie.
Module M := PositiveMap.
Definition index (key : VarOrder.T) :=
  match key with N0 => xH | Npos p => xO p end.
Definition put key (tree : M.t unit) := M.add (index key) tt tree.
Definition seen key (tree : M.t unit) :=
  match M.find (index key) tree with Some _ => true | None => false end.
Lemma seen_put key other tree :
  seen key (put other tree) = (key == other) || seen key tree.
Proof.
  unfold seen, put. case Eq: (key == other).
  - move/eqP: Eq => ->. by rewrite M.gss.
  - rewrite M.gso; first reflexivity.
    move/eqP: Eq. by destruct key,other; simpl; congruence.
Qed.
Fixpoint collect (xs : seq VarOrder.T) :=
  match xs with [::] => M.empty unit | x::tl => put x (collect tl) end.
Lemma seen_collect key xs : seen key (collect xs) = (key \in xs).
Proof.
  elim: xs => [|x tl IH].
  - by rewrite /seen /= M.gempty.
  - by rewrite in_cons /= seen_put IH.
Qed.
Fixpoint fresh (keys : seq VarOrder.T) tree :=
  match keys with
  | [::] => true
  | k :: tl => ~~ seen k tree && fresh tl (put k tree)
  end.
Lemma fresh_list keys tree :
  fresh keys tree = true ->
  List.NoDup keys /\ (forall k, List.In k keys -> seen k tree = false).
Proof.
  elim: keys tree => [|x tl IH] tree /=.
  - split; [constructor | by move=> k []].
  - move/andP=> [/negPf Absent Scan].
    have [Unique Outside] := IH _ Scan.
    split.
    + constructor; last exact Unique.
      move=> Member. have Bad := Outside _ Member.
      by rewrite seen_put eqxx in Bad.
    + move=> k [<-|Member]; first exact Absent.
      have Step := Outside _ Member.
      rewrite seen_put in Step. apply Bool.orb_false_iff in Step. exact (proj2 Step).
Qed.
Lemma disjoint keys known :
  fresh keys (collect known) = true ->
  List.NoDup keys /\ (forall k, List.In k keys -> ~ List.In k known).
Proof.
  move=> Scan. have [Unique Outside] := fresh_list _ _ Scan.
  split; first exact Unique.
  move=> k Key Member. have Absent := Outside k Key.
  rewrite seen_collect in Absent. clear Scan Outside.
  elim: known Member Absent => [|x tl IH] //=.
  move=> [<-|Member]; rewrite in_cons; first by rewrite eqxx.
  move=> H. apply Bool.orb_false_iff in H. exact (IH Member (proj2 H)).
Qed.
End KeyTrie.


Module NSC := LoCircuit.LoCircuit.

(* Compute both lists from the generated module. *)
Definition nut_pending := NSC.pending lo_module_0_stmts.
Definition nut_initial_known :=
  map NSC.port_id (filter NSC.is_input lo_module_0_ports) ++
  NSC.reg_ids lo_module_0_stmts.

Definition indexed_pending (regs : KeyTrie.M.t unit) (ss : seq NSC.stmt) :=
  filter (fun st => match st with
    | Sskip | Swire _ _ | Sreg _ => false
    | Sfcnct v _ | Sinvalid v => ~~ KeyTrie.seen v regs
    | _ => true end) ss.
Lemma indexed_pending_exact ss :
  indexed_pending (KeyTrie.collect (NSC.reg_ids ss)) ss = NSC.pending ss.
Proof.
  unfold indexed_pending, NSC.pending. generalize (NSC.reg_ids ss) => regs.
  elim: ss => [|st tl IH] //=. rewrite IH.
  by destruct st; try rewrite KeyTrie.seen_collect.
Qed.
Lemma nut_pending_fresh_certificate :
  KeyTrie.fresh (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.pending_targets nut_pending) (KeyTrie.collect nut_initial_known) = true.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.

Theorem nut_pending_targets_nodup :
  List.NoDup (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.pending_targets nut_pending).
Proof.
  exact (proj1 (KeyTrie.disjoint _ _ nut_pending_fresh_certificate)).
Qed.

Theorem nut_pending_targets_disjoint_initial_known :
  firrtl.LoFormalNodeEquations.LoFormalNodeEquations.targets_disjoint_known nut_pending nut_initial_known.
Proof.
  exact (proj2 (KeyTrie.disjoint _ _ nut_pending_fresh_certificate)).
Qed.


Lemma nutcore_top_lookup :
 NSC.find_module (N.of_nat 0) [::lo_module_0] =
 Some (@FInmod VarOrder.T (N.of_nat 0) lo_module_0_ports lo_module_0_stmts).
Proof. reflexivity. Qed.

Lemma nutcore_port_identifiers_unique : uniq (map NSC.port_id lo_module_0_ports) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma nutcore_instance_free : instance_free lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma snode_is_pending statements sink body :
 List.In (@Snode VarOrder.T sink body) statements ->
 List.In (@Snode VarOrder.T sink body) (NSC.pending statements).
Proof.
 move=> Member. unfold NSC.pending. apply List.filter_In. split;
 [exact Member|reflexivity].
Qed.

Lemma nth_list_member (A:Type) (fallback:A) ss index : index < size ss -> List.In (nth fallback ss index) ss.
Proof. elim: ss index => [|head tail IH] [|index] //= Bound; first by left.
 right. apply IH. exact Bound. Qed.

Lemma selected_nth_member {A : Type} (default : A) xs indices :
 (forall i, List.In i indices -> (i < size xs)%nat) ->
 forall x, List.In x (map (nth default xs) indices) -> List.In x xs.
Proof.
 intros Bounds x Member. apply List.in_map_iff in Member as [i [Equal Member]].
 subst x. exact (nth_list_member _ _ _ _ (Bounds i Member)).
Qed.
