From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
Module KnownStoreWidths.




(* Only values already in the settlement known set are constrained. *)
Definition typed_known (te : TE.env) (known : seq VarOrder.T) (store : Store.t) :=
 forall id, List.In id known -> size (Store.acc id store) = sizeof_fgtyp (TE.vtyp id te).
Lemma fit_width typ word : size (firrtl.LoCircuit.LoCircuit.fit typ word) = sizeof_fgtyp typ.
Proof.
 destruct typ; unfold firrtl.LoCircuit.LoCircuit.fit; rewrite size_take ?size_sext ?size_zext -maxnE;
 apply/minn_idPl; exact (leq_maxr _ _).
Qed.
Lemma update_known te known store sink word :
 typed_known te known store -> size word = sizeof_fgtyp (TE.vtyp sink te) ->
 typed_known te (sink :: known) (Store.upd sink word store).
Proof.
 intros Typed Width id Member. case Same: (id == sink).
 - move/eqP: Same => Same. subst id. rewrite Store.acc_upd_eq; [exact Width|reflexivity].
 - have Different : id != sink by rewrite Same.
   rewrite (Store.acc_upd_neq Different). apply Typed.
   destruct Member as [Equal|Member]; [subst id; rewrite eqxx in Same; discriminate|exact Member].
Qed.
Lemma update_node_known te known store sink typ word :
 typed_known te known store -> size word = sizeof_fgtyp typ ->
 typed_known (TE.add sink typ te) (sink :: known) (Store.upd sink word store).
Proof.
 intros Typed Width id Member. case Same: (id == sink).
 - rewrite (TE.vtyp_add_eq Same) (Store.acc_upd_eq Same). exact Width.
 - have Different : id != sink by rewrite Same.
   rewrite (TE.vtyp_add_neq Different) (Store.acc_upd_neq Different). apply Typed.
   destruct Member as [Equal|Member]; [subst id; rewrite eqxx in Same; discriminate|exact Member].
Qed.
Lemma node_preserves choices phase path modules memories reads child sink body te known store children
 next_store next_types produced next_children :
 typed_known te known store ->
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Snode VarOrder.T sink body) store te children =
 Some (next_store,next_types,produced,next_children) ->
 typed_known next_types (produced ++ known) next_store.
Proof.
 intros Typed Run. cbn [firrtl.LoFormalCircuit.LoFormalCircuit.settle_action] in Run.
 destruct (firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) body store te) as [word|]; last discriminate.
 injection Run as StoreEqual TypesEqual ProducedEqual ChildrenEqual. subst next_store next_types produced next_children.
 apply update_node_known; [exact Typed|apply fit_width].
Qed.
Lemma connection_preserves choices phase path modules memories reads child sink body te known store children
 next_store next_types produced next_children :
 typed_known te known store ->
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Sfcnct VarOrder.T sink body) store te children =
 Some (next_store,next_types,produced,next_children) ->
 typed_known next_types (produced ++ known) next_store.
Proof.
 intros Typed Run. cbn [firrtl.LoFormalCircuit.LoFormalCircuit.settle_action] in Run.
 destruct (TE.find sink te) as [typ|] eqn:Found; last discriminate.
 destruct (firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody sink) body store te) as [word|]; last discriminate.
 injection Run as StoreEqual TypesEqual ProducedEqual ChildrenEqual. subst next_store next_types produced next_children.
 apply update_known; first exact Typed.
 unfold TE.vtyp. rewrite Found. apply fit_width.
Qed.
Lemma invalid_preserves choices phase path modules memories reads child sink te known store children
 next_store next_types produced next_children :
 typed_known te known store ->
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Sinvalid VarOrder.T sink) store te children =
 Some (next_store,next_types,produced,next_children) ->
 typed_known next_types (produced ++ known) next_store.
Proof.
 intros Typed Run. cbn [firrtl.LoFormalCircuit.LoFormalCircuit.settle_action] in Run.
 destruct (TE.find sink te) as [typ|] eqn:Found; last discriminate.
 destruct (firrtl.LoFormalExpr.LoFormalExpr.choose_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.SinkSite sink) typ) as [word|] eqn:Value; last discriminate.
 injection Run as StoreEqual TypesEqual ProducedEqual ChildrenEqual. subst next_store next_types produced next_children.
 apply update_known; first exact Typed.
 unfold TE.vtyp. rewrite Found. exact (proj2 (firrtl.LoFormalExpr.LoFormalExpr.choose_value_width _ _ _ _ _ _ Value)).
Qed.
Lemma known_uint_width te known store id width :
 typed_known te known store -> List.In id known -> TE.vtyp id te = Fuint width ->
 size (Store.acc id store) = width.
Proof. intros Typed Member Typ. by rewrite (Typed id Member) Typ. Qed.

(* Latency-zero memories preserve known widths if memory data words have the
   declared width and the read-data sink retains that declared type. *)
Lemma async_read_preserves port mem oldmem oldreads te known store loaded :
 read_latency mem = 0 -> TE.vtyp (data port) te = data_type mem ->
 (forall address, size (oldmem address) = sizeof_fgtyp (data_type mem)) ->
 typed_known te known store ->
 firrtl.LoCircuit.LoCircuit.load_reads [::port] mem oldmem oldreads store = Some loaded ->
 typed_known te (data port :: known) loaded.
Proof.
 intros Latency Typ Memory Typed Run. cbn [firrtl.LoCircuit.LoCircuit.load_reads] in Run. rewrite Latency in Run.
 change ((if Store.acc (en port) store == [::false] then
 Some (Store.upd (data port) (firrtl.LoCircuit.LoCircuit.zeros_of (data_type mem)) store)
 else if (Store.acc (en port) store == [::true]) && (to_nat (Store.acc (addr port) store) < depth mem)
 then Some (Store.upd (data port) (oldmem (Store.acc (addr port) store)) store)
 else None) = Some loaded) in Run.
 destruct (Store.acc (en port) store == [::false]) eqn:Disabled.
 - injection Run as Equal. subst loaded. apply update_known; first exact Typed.
   rewrite Typ. unfold firrtl.LoCircuit.LoCircuit.zeros_of. exact (size_zeros _).
 - destruct ((Store.acc (en port) store == [::true]) && (to_nat (Store.acc (addr port) store) < depth mem)) eqn:Enabled; last discriminate.
   injection Run as Equal. subst loaded. apply update_known; first exact Typed.
   rewrite Typ. apply Memory.
Qed.
Lemma zero_memory_width typ address :
 size ((fun _ : bits => firrtl.LoCircuit.LoCircuit.zeros_of typ) address) = sizeof_fgtyp typ.
Proof. unfold firrtl.LoCircuit.LoCircuit.zeros_of. exact (size_zeros _). Qed.
Lemma async_memory_action_preserves choices phase path modules memories reads child mem port te known store children
 next_store next_types produced next_children :
 reader mem = [::port] -> read_latency mem = 0 ->
 TE.vtyp (data port) te = data_type mem ->
 (forall address, size (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) memories address) = sizeof_fgtyp (data_type mem)) ->
 typed_known te known store ->
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Smem VarOrder.T mem) store te children =
 Some (next_store,next_types,produced,next_children) ->
 typed_known next_types (produced ++ known) next_store.
Proof.
 intros Ports Latency Typ Memory Typed Run. cbn [firrtl.LoFormalCircuit.LoFormalCircuit.settle_action] in Run.
 destruct (firrtl.LoCircuit.LoCircuit.load_reads (reader mem) mem (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) memories) reads store) as [loaded|] eqn:Load; last discriminate.
 injection Run as StoreEqual TypesEqual ProducedEqual ChildrenEqual. subst next_store next_types produced next_children.
 unfold firrtl.LoCircuit.LoCircuit.read_ids. rewrite Ports. rewrite Ports in Load.
 exact (async_read_preserves port mem (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) memories) reads te known store loaded Latency Typ Memory Typed Load).
Qed.
(* Fits SettleAllowedTransport's Rel te known children oldstore newstore. *)
Definition target_width_relation (te : TE.env) (known : seq VarOrder.T)
 (_ : firrtl.LoCircuit.LoCircuit.circuit_state) (_ target : Store.t) := typed_known te known target.
Print Assumptions async_memory_action_preserves.
Print Assumptions node_preserves.
Print Assumptions connection_preserves.
Print Assumptions invalid_preserves.
Print Assumptions async_read_preserves.
End KnownStoreWidths.
