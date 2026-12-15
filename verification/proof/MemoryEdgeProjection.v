From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Module MemoryEdgeProjection.

Definition outside identifier (st:firrtl.LoCircuit.LoCircuit.stmt) := match st with Smem mem=>identifier != mid mem | _=>true end.
Definition is_memory (st:firrtl.LoCircuit.LoCircuit.stmt) := match st with Smem _=>true | _=>false end.
Lemma edge_memories_filter ss known store memories reads :
 firrtl.LoCircuit.LoCircuit.edge_memories ss known store memories reads = firrtl.LoCircuit.LoCircuit.edge_memories (filter is_memory ss) known store memories reads.
Proof.
 elim: ss memories reads => [|st tail IH] memories reads; first reflexivity.
 destruct st; cbn [firrtl.LoCircuit.LoCircuit.edge_memories filter is_memory]; try exact (IH memories reads).
 case Ready: (all _ _ && all _ _); last reflexivity.
 destruct (firrtl.LoCircuit.LoCircuit.writes _ _ _ _ _) as [written|]; last reflexivity.
 destruct (firrtl.LoCircuit.LoCircuit.sample_reads _ _ _ _ _) as [sampled|]; last reflexivity.
 exact (IH _ _).
Qed.
Lemma edge_memories_app prefix suffix known store memories reads :
 firrtl.LoCircuit.LoCircuit.edge_memories (prefix++suffix) known store memories reads =
 match firrtl.LoCircuit.LoCircuit.edge_memories prefix known store memories reads with
 | Some (middle,sampled) => firrtl.LoCircuit.LoCircuit.edge_memories suffix known store middle sampled
 | None => None end.
Proof.
 elim: prefix memories reads => [|st tail IH] memories reads; first reflexivity.
 destruct st; cbn [cat firrtl.LoCircuit.LoCircuit.edge_memories]; try exact (IH memories reads).
 case Ready: (all _ _ && all _ _); last reflexivity.
 destruct (firrtl.LoCircuit.LoCircuit.writes _ _ _ _ _) as [written|]; last reflexivity.
 destruct (firrtl.LoCircuit.LoCircuit.sample_reads _ _ _ _ _) as [sampled|]; last reflexivity.
 exact (IH _ _).
Qed.
Lemma edge_memories_frame ss known store identifier memories reads final final_reads :
 all (outside identifier) ss = true ->
 firrtl.LoCircuit.LoCircuit.edge_memories ss known store memories reads = Some (final,final_reads) ->
 firrtl.LoCircuit.LoCircuit.get_memory identifier final = firrtl.LoCircuit.LoCircuit.get_memory identifier memories.
Proof.
 elim: ss memories reads => [|st tail IH] memories reads; first by move=> _ [= <- _].
 move=> /andP[Outside Tail] Run.
 destruct st; cbn [firrtl.LoCircuit.LoCircuit.edge_memories] in Run; try exact (IH _ _ Tail Run).
 case Ready: (all _ _ && all _ _) in Run; last discriminate.
 destruct (firrtl.LoCircuit.LoCircuit.writes _ _ _ _ _) as [written|] eqn:Write in Run; last discriminate.
 destruct (firrtl.LoCircuit.LoCircuit.sample_reads _ _ _ _ _) as [sampled|] eqn:Read in Run; last discriminate.
 rewrite (IH _ _ Tail Run). unfold firrtl.LoCircuit.LoCircuit.get_memory.
 rewrite TE.Lemmas.find_add_neq; first reflexivity.
 change ((identifier != mid f) = true) in Outside. exact (negP Outside).
Qed.
Theorem selected_memory_write prefix suffix mem known store memories reads final final_reads :
 all (outside (mid mem)) prefix = true ->
 all (outside (mid mem)) suffix = true ->
 firrtl.LoCircuit.LoCircuit.edge_memories (prefix ++ @Smem VarOrder.T mem :: suffix) known store memories reads = Some (final,final_reads) ->
 firrtl.LoCircuit.LoCircuit.writes (writer mem) mem store (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) memories) [::] = Some (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) final).
Proof.
 move=> Before After. rewrite edge_memories_app.
 destruct (firrtl.LoCircuit.LoCircuit.edge_memories prefix known store memories reads) as [[middle sampled]|] eqn:Prefix; last discriminate.
 cbn [firrtl.LoCircuit.LoCircuit.edge_memories].
 case Ready: (all _ _ && all _ _); last discriminate.
 destruct (firrtl.LoCircuit.LoCircuit.writes _ _ _ _ _) as [written|] eqn:Write; last discriminate.
 destruct (firrtl.LoCircuit.LoCircuit.sample_reads _ _ _ _ _) as [sampled'|] eqn:Read; last discriminate.
 move=> Suffix.
 have First := edge_memories_frame _ _ _ _ _ _ _ _ Before Prefix.
 have Last := edge_memories_frame _ _ _ _ _ _ _ _ After Suffix.
 rewrite First in Write. rewrite Last /firrtl.LoCircuit.LoCircuit.get_memory TE.Lemmas.find_add_eq; last reflexivity.
 exact Write.
Qed.
Print Assumptions selected_memory_write.
End MemoryEdgeProjection.
