From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import LoCircuit LoFormalNodeEquations.




Lemma input_lookup_key_member {A : Type} key (sample : seq (VarOrder.T * A)) value :
  firrtl.LoCircuit.LoCircuit.lookup key sample = Some value -> List.In key (map fst sample).
Proof.
  induction sample as [|[head data] rest IH]; [discriminate|].
  cbn [firrtl.LoCircuit.LoCircuit.lookup]. case Equal: (key == head).
  - intros _. left. symmetry. exact (eqP Equal).
  - intros Found. right. exact (IH Found).
Qed.

Lemma input_all_member {A : Type} (predicate : A -> bool) xs :
  all predicate xs = true ->
  forall element, List.In element xs -> predicate element = true.
Proof.
  induction xs as [|head rest IH]; [intros _ element Member; contradiction|].
  move/andP => [Head Tail] element [Equal|Member].
  - subst element. exact Head.
  - exact (IH Tail element Member).
Qed.

Lemma input_mapped_filter_incl {A B : Type} (f : A -> B) (predicate : A -> bool) xs :
  List.incl (map f (filter predicate xs)) (map f xs).
Proof.
  induction xs as [|head rest IH]; [intros element Member; contradiction|].
  cbn [filter]. case Test: (predicate head); cbn [map].
  - intros element [Equal|Member].
    + left. exact Equal.
    + right. exact (IH element Member).
  - intros element Member. right. exact (IH element Member).
Qed.

Lemma input_mapped_filter_nodup {A B : Type} (f : A -> B) (predicate : A -> bool) xs :
  List.NoDup (map f xs) -> List.NoDup (map f (filter predicate xs)).
Proof.
  induction xs as [|head rest IH]; [intros _; constructor|].
  intros Unique. inversion Unique as [|first tail Absent RestUnique]; subst.
  cbn [filter]. case Test: (predicate head); cbn [map].
  - constructor.
    + intro Member. apply Absent.
      exact (input_mapped_filter_incl f predicate rest _ Member).
    + exact (IH RestUnique).
  - exact (IH RestUnique).
Qed.

Lemma valid_sample_contains_input_port_keys ports sample :
  firrtl.LoCircuit.LoCircuit.valid_sample ports sample = true ->
  List.incl (map firrtl.LoCircuit.LoCircuit.port_id (filter firrtl.LoCircuit.LoCircuit.is_input ports)) (map fst sample).
Proof.
  unfold firrtl.LoCircuit.LoCircuit.valid_sample. move/andP => [_ Inputs] key Member.
  apply List.in_map_iff in Member as [port [Equal Member]].
  subst key.
  have Good := input_all_member (fun port => firrtl.LoCircuit.LoCircuit.input_ok port sample) (filter firrtl.LoCircuit.LoCircuit.is_input ports) Inputs port Member.
  unfold firrtl.LoCircuit.LoCircuit.input_ok in Good.
  case Found: (firrtl.LoCircuit.LoCircuit.lookup (firrtl.LoCircuit.LoCircuit.port_id port) sample) in Good; last discriminate.
  eapply input_lookup_key_member. exact Found.
Qed.

(* The sample order is arbitrary. Coverage of the distinct input-port keys and
   equal cardinalities suffice to rule out any additional sample key. *)
Theorem valid_sample_key_in_input_ports ports sample :
  uniq (map firrtl.LoCircuit.LoCircuit.port_id ports) = true ->
  firrtl.LoCircuit.LoCircuit.valid_sample ports sample = true ->
  List.incl (map fst sample) (map firrtl.LoCircuit.LoCircuit.port_id (filter firrtl.LoCircuit.LoCircuit.is_input ports)).
Proof.
  intros PortUnique Valid.
  have WholeUnique := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.uniq_implies_NoDup (map firrtl.LoCircuit.LoCircuit.port_id ports) PortUnique.
  have InputUnique := input_mapped_filter_nodup firrtl.LoCircuit.LoCircuit.port_id firrtl.LoCircuit.LoCircuit.is_input ports WholeUnique.
  have Covered := valid_sample_contains_input_port_keys ports sample Valid.
  have Sizes : size sample = size (filter firrtl.LoCircuit.LoCircuit.is_input ports).
  { unfold firrtl.LoCircuit.LoCircuit.valid_sample in Valid. move/andP: Valid => [/andP [_ /eqP Sizes] _]. exact Sizes. }
  apply List.NoDup_length_incl; [exact InputUnique| |exact Covered].
  rewrite !List.map_length.
  change (PeanoNat.Nat.le (size sample) (size (filter firrtl.LoCircuit.LoCircuit.is_input ports))).
  rewrite Sizes. apply PeanoNat.Nat.le_refl.
Qed.

Theorem targets_disjoint_valid_sample todo ports sample registers :
  uniq (map firrtl.LoCircuit.LoCircuit.port_id ports) = true ->
  firrtl.LoCircuit.LoCircuit.valid_sample ports sample = true ->
  firrtl.LoFormalNodeEquations.LoFormalNodeEquations.targets_disjoint_known todo
    (map firrtl.LoCircuit.LoCircuit.port_id (filter firrtl.LoCircuit.LoCircuit.is_input ports) ++ registers) ->
  firrtl.LoFormalNodeEquations.LoFormalNodeEquations.targets_disjoint_known todo (map fst sample ++ registers).
Proof.
  intros Unique Valid Disjoint identifier Target Known.
  apply (Disjoint identifier Target).
  apply List.in_app_iff in Known. apply List.in_app_iff.
  destruct Known as [Input|Register].
  - left. exact (valid_sample_key_in_input_ports ports sample Unique Valid identifier Input).
  - right. exact Register.
Qed.

Print Assumptions valid_sample_key_in_input_ports.
Print Assumptions targets_disjoint_valid_sample.
