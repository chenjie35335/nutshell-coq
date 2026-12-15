From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
Module SettlementActionTransport.





Lemma expression_total choices phase path root body te store :
 firrtl.LoFormalExpr.LoFormalExpr.well_formed_choices choices -> firrtl.LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body te = true ->
 exists word, firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path root body store te = Some word.
Proof.
 intros Well Explicit.
 exact (firrtl.LoFormalExpr.LoFormalExpr.well_formed_expression_total body te Explicit choices Well phase path root [::] store).
Qed.

Lemma node_total choices phase path modules memories reads child sink body te store children :
 firrtl.LoFormalExpr.LoFormalExpr.well_formed_choices choices -> firrtl.LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body te = true ->
 exists next_store,
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Snode VarOrder.T sink body) store te children =
 Some (next_store, TE.add sink (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) te, [::sink], children).
Proof.
 intros Well Explicit.
 have [word Value] := expression_total choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) body te store Well Explicit.
 cbn [firrtl.LoFormalCircuit.LoFormalCircuit.settle_action]. rewrite Value. eexists. reflexivity.
Qed.

Lemma node_transport choices phase path modules memories reads child sink body te store target children
 next_store next_types produced next_children :
 firrtl.LoFormalExpr.LoFormalExpr.well_formed_choices choices -> firrtl.LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body te = true ->
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Snode VarOrder.T sink body) store te children =
 Some (next_store,next_types,produced,next_children) ->
 exists target_next,
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Snode VarOrder.T sink body) target te children =
 Some (target_next,next_types,produced,next_children).
Proof.
 intros Well Explicit Run. cbn [firrtl.LoFormalCircuit.LoFormalCircuit.settle_action] in Run.
 destruct (firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) body store te) as [word|] eqn:Value; last discriminate.
 injection Run as StoreEqual TypesEqual ProducedEqual ChildrenEqual. subst next_store next_types produced next_children. exact (node_total choices phase path modules memories reads child sink body te target children Well Explicit).
Qed.

Lemma connection_transport choices phase path modules memories reads child sink body te store target children
 next_store next_types produced next_children :
 firrtl.LoFormalExpr.LoFormalExpr.well_formed_choices choices -> firrtl.LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body te = true ->
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Sfcnct VarOrder.T sink body) store te children =
 Some (next_store,next_types,produced,next_children) ->
 exists target_next,
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Sfcnct VarOrder.T sink body) target te children =
 Some (target_next,next_types,produced,next_children).
Proof.
 intros Well Explicit Run. cbn [firrtl.LoFormalCircuit.LoFormalCircuit.settle_action] in Run |- *.
 destruct (TE.find sink te) as [typ|] eqn:Found; last discriminate.
 destruct (firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody sink) body store te) as [word|] eqn:Value; last discriminate.
 injection Run as StoreEqual TypesEqual ProducedEqual ChildrenEqual. subst next_store next_types produced next_children.
 have [target_word Target] := expression_total choices phase path (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody sink) body te target Well Explicit.
 rewrite Target. eexists. reflexivity.
Qed.

(* An invalid sink's choice is independent of store already; source success
   supplies both the type lookup and the exact choice witness. *)
Lemma invalid_transport choices phase path modules memories reads child sink te store target children
 next_store next_types produced next_children :
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Sinvalid VarOrder.T sink) store te children =
 Some (next_store,next_types,produced,next_children) ->
 exists target_next,
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Sinvalid VarOrder.T sink) target te children =
 Some (target_next,next_types,produced,next_children).
Proof.
 intro Run. cbn [firrtl.LoFormalCircuit.LoFormalCircuit.settle_action] in Run |- *.
 destruct (TE.find sink te) as [typ|] eqn:Found; last discriminate.
 destruct (firrtl.LoFormalExpr.LoFormalExpr.choose_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.SinkSite sink) typ) as [word|] eqn:Value; last discriminate.
 injection Run as StoreEqual TypesEqual ProducedEqual ChildrenEqual. subst next_store next_types produced next_children. eexists. reflexivity.
Qed.

(* Asynchronous reads are not total on arbitrary stores. This premise must be
   discharged from actual read-enable/address bounds, not silently assumed. *)
Lemma memory_transport choices phase path modules memories reads child mem te store target children
 next_store next_types produced next_children :
 (exists loaded, firrtl.LoCircuit.LoCircuit.load_reads (reader mem) mem (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) memories) reads target = Some loaded) ->
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Smem VarOrder.T mem) store te children =
 Some (next_store,next_types,produced,next_children) ->
 exists target_next,
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Smem VarOrder.T mem) target te children =
 Some (target_next,next_types,produced,next_children).
Proof.
 intros [loaded Load] Run. cbn [firrtl.LoFormalCircuit.LoFormalCircuit.settle_action] in Run |- *.
 destruct (firrtl.LoCircuit.LoCircuit.load_reads (reader mem) mem (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) memories) reads store) as [old_loaded|] eqn:Old; last discriminate.
 injection Run as StoreEqual TypesEqual ProducedEqual ChildrenEqual. subst next_store next_types produced next_children. rewrite Load. eexists. reflexivity.
Qed.
Print Assumptions node_transport.
Print Assumptions connection_transport.
Print Assumptions invalid_transport.
Print Assumptions memory_transport.
End SettlementActionTransport.
