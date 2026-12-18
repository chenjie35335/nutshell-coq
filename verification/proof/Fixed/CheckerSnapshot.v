From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith FMapPositive.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification
 LoFormalNodeEquations LoFormalSnapshots.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoRunObservation LoRootInstances X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic ResetExecution.

Module CheckerSnapshot.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module V := LoVerification.LoVerification.
Export SharedCircuitAliases.ExportNodes.
Module X := X0ConnectionEquations.X0ConnectionEquations.
Module M := PositiveMap.
Module L := LoFirrtl.

(* One pass records which identifiers are nodes, and whether each last
   definition has a one-bit comparison type for every input environment. *)
Definition comparison (e : fexpr VarOrder.T) :=
 match e with Eprim_binop (Bcomp _) _ _ => true | _ => false end.
Lemma comparison_type e te :
 comparison e -> L.type_of_fexpr e te = Fuint 1.
Proof.
 destruct e; try discriminate.
 match goal with op : ebinop |- _ => destruct op end; try discriminate. reflexivity.
Qed.

Definition advance (t : M.t bool) (st : C.stmt) :=
 match st with
 | Snode v e => M.add (KeyTrie.index v) (comparison e) t
 | _ => t
 end.
Definition scan (ss : seq C.stmt) (t : M.t bool) := List.fold_left advance ss t.
Definition lookup v (t : M.t bool) := M.find (KeyTrie.index v) t.
Lemma lookup_write v w flag t :
 lookup v (M.add (KeyTrie.index w) flag t) =
 if v == w then Some flag else lookup v t.
Proof.
 unfold lookup. case Eq: (v == w).
 - move/eqP: Eq => ->. apply M.gss.
 - apply M.gso. move/eqP: Eq. by destruct v,w; simpl; congruence.
Qed.
Lemma scan_absent v ss : forall t,
 lookup v (scan ss t) = None ->
 all (X.type_node_outside v) ss /\ lookup v t = None.
Proof.
 elim: ss => [|st tl IH] t /=; first by move=> H; split.
 move=> Seen. have [Tail Head] := IH _ Seen. rewrite Tail andbT.
 destruct st as [|wid wt|reg|mem|inst|sink body|sink body|sink|cond yes no|clk en ret];
  try exact (conj erefl Head).
 cbn [advance] in Head. rewrite lookup_write in Head.
 cbn [X.type_node_outside]. case Eq: (v == sink); rewrite Eq in Head; first discriminate.
 exact (conj erefl Head).
Qed.
Lemma scan_type v ss : forall t te,
 (lookup v t = Some true -> TE.vtyp v te = Fuint 1) ->
 lookup v (scan ss t) = Some true ->
 TE.vtyp v (V.node_types ss te) = Fuint 1.
Proof.
 elim: ss => [|st tl IH] t te Step; first exact Step.
 change (lookup v (scan tl (advance t st)) = Some true ->
   TE.vtyp v (V.node_types tl (match st with
    | Snode sink body => TE.add sink (L.type_of_fexpr body te) te
    | _ => te end)) = Fuint 1).
 apply IH. destruct st as [|wid wt|reg|mem|inst|sink body|sink body|sink|cond yes no|clk en ret];
   try exact Step.
 cbn [advance]. rewrite lookup_write. case Eq: (v == sink).
 - rewrite (TE.vtyp_add_eq Eq). move=> [= Comp]. exact (comparison_type body te Comp).
 - have Diff : v != sink by rewrite Eq.
   rewrite (TE.vtyp_add_neq Diff). exact Step.
Qed.
Lemma complete_last n ss : forall te,
 V.complete_types n.+1 ss te = V.node_types ss (V.complete_types n ss te).
Proof. elim: n => [|n IH] te; first reflexivity. simpl. exact (IH (V.node_types ss te)). Qed.
Lemma filtered (A:Type) (p q:A -> bool) xs :
 all p xs -> all p (filter q xs).
Proof.
 elim: xs => [|x tl IH] //=. move/andP=> [H T]. case: (q x); last exact (IH T).
 by rewrite /= H (IH T).
Qed.
Definition table := scan lo_module_0_stmts (M.empty bool).
Definition base := C.type_env lo_module_0_ports lo_module_0_stmts.
Definition canonical := V.complete_types (size lo_module_0_stmts) lo_module_0_stmts base.
Lemma find_type v a b : TE.find v a = TE.find v b -> TE.vtyp v a = TE.vtyp v b.
Proof. unfold TE.vtyp. move=> Same. by rewrite Same. Qed.
Lemma nonempty : 0 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env.
Theorem predicate_type v : lookup v table = Some true -> TE.vtyp v canonical = Fuint 1.
Proof.
 move=> Seen. unfold canonical. have Positive := nonempty.
 destruct (size lo_module_0_stmts) as [|n]; first discriminate.
 rewrite complete_last. apply (scan_type v lo_module_0_stmts (M.empty bool) _); last exact Seen.
 unfold lookup. rewrite M.gempty. discriminate.
Qed.
Lemma no_node v : lookup v table = None -> all (X.type_node_outside v) nut_pending.
Proof.
 move=> Absent. unfold nut_pending,C.pending. apply filtered.
 exact (proj1 (scan_absent v lo_module_0_stmts (M.empty bool) Absent)).
Qed.

(* Every component is obtained from the same successful evaluation. *)
Record snapshot choices phase states (state : C.module_state) (te : TE.env) : Prop := {
 root : C.state_at [::] states = Some state;
 frame : forall v, lookup v table = None -> TE.vtyp v te = TE.vtyp v base;
 nodes : forall v e, List.In (@Snode VarOrder.T v e) lo_module_0_stmts ->
   N.final_node_equation choices phase [::] te (C.current_values state) v e;
 connections : forall v e, List.In (@Sfcnct VarOrder.T v e) nut_pending ->
   X.final_connection_equation choices phase [::] te (C.current_values state) v e
}.
Arguments root {choices phase states state te} _.
Arguments frame {choices phase states state te} _ _ _.
Arguments nodes {choices phase states state te} _ _ _ _.
Arguments connections {choices phase states state te} _ _ _ _.
Strategy -100 [nut_initial_known nut_pending].
Local Opaque C.pending.
Theorem evaluated choices phase previous sample resetting states :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 exists state te, snapshot choices phase states state te.
Proof.
 move=> Run.
 have Valid : C.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := @targets_disjoint_valid_sample nut_pending lo_module_0_ports sample
   (C.reg_ids lo_module_0_stmts) nutcore_port_identifiers_unique Valid
   nut_pending_targets_disjoint_initial_known.
 have [state [Root Snapshot]] := LoFormalSnapshots.LoFormalSnapshots.eval_module_settlement_snapshot
  choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting states Run.
 destruct Snapshot as [ps [ss [s [rs [te [known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite nutcore_top_lookup in Actual.
 have Eq := Some_inj Actual.
 have P := f_equal (fun m : C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) Eq.
 have S := f_equal (fun m : C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) Eq.
 cbn in P,S. subst ps ss.
 exists state,te. constructor; first exact Root.
 - move=> v Absent.
   have Same : TE.find v te = TE.find v base.
   { eapply X.x0_settle_type_frame; [exact Settle|exact (no_node v Absent)]. }
   exact (find_type v te base Same).
 - move=> v e Member. have Pending := snode_is_pending _ _ _ Member.
   eapply N.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup.
 - move=> v e Member.
   eapply X.successful_settle_connection_equations; eassumption || exact nut_pending_targets_nodup.
Qed.
Theorem observed choices inputs result :
 generated_lo_run choices inputs = Some result ->
 exists state te, snapshot choices (R.observation_phase inputs) (C.final_state result) state te.
Proof.
 move=> Run. eapply (successful_run_observation choices (0%num) [::lo_module_0] inputs result
   (fun phase states => exists state te, snapshot choices phase states state te));
   last exact (ResetExecution.generated_run_original choices inputs result Run).
 move=> phase previous sample resetting states Evaluation.
 exact (evaluated choices phase previous sample resetting states Evaluation).
Qed.
Print Assumptions observed.
End CheckerSnapshot.
