From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require NutCoreModel NutCoreMemoryReadTransport KnownStoreWidths CSRReplayStaticAction CSRReplayMemoryClockValues.
Module CSRReplayMemoryMapWidths.
Definition compatible (left right : fstmt VarOrder.T) := match left,right with
 | Smem m,Smem n => (mid m == mid n) ==> (data_type m == data_type n)
 | _,_ => true end.
Lemma actual_memory_types_compatible : all (fun left => all (compatible left) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
Lemma same_memory_type mem other :
 List.In (@Smem VarOrder.T mem) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements ->
 List.In (@Smem VarOrder.T other) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements ->
 mid mem = mid other -> data_type mem = data_type other.
Proof.
 intros Member Other Equal.
 have Row:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_memory_types_compatible Member.
 have Pair:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Row Other.
 cbn [compatible] in Pair. rewrite Equal eqxx in Pair. exact (elimT eqP Pair).
Qed.
Lemma writes_typed mem store ps : forall oldmem used written,
 (forall address, size (oldmem address) = sizeof_fgtyp (data_type mem)) ->
 LoCircuit.LoCircuit.writes ps mem store oldmem used = Some written ->
 forall address, size (written address) = sizeof_fgtyp (data_type mem).
Proof.
 induction ps as [|port tail IH]; intros oldmem used written Typed Run.
 - cbn [LoCircuit.LoCircuit.writes] in Run. injection Run as Equal. subst written. exact Typed.
 - cbn [LoCircuit.LoCircuit.writes] in Run.
   case Disabled:((Store.acc (en0 port) store == [::false]) || (Store.acc (mask port) store == [::false])) in Run.
   + exact (IH oldmem used written Typed Run).
   + case Clock:(Store.acc (clk0 port) store != [::true]) in Run; first discriminate.
     case Enabled:((Store.acc (en0 port) store == [::true]) && (Store.acc (mask port) store == [::true]) && (to_nat (Store.acc (addr0 port) store) < depth mem) && ~~ (Store.acc (addr0 port) store \in used)) in Run; last discriminate.
     have Updated : forall address, size ((LoFirrtl.memupd (Store.acc (addr0 port) store) (LoCircuit.LoCircuit.fit (data_type mem) (Store.acc (data0 port) store)) oldmem) address) = sizeof_fgtyp (data_type mem).
     { intro address. unfold LoFirrtl.memupd. case Equal:(address == Store.acc (addr0 port) store).
       - exact (KnownStoreWidths.KnownStoreWidths.fit_width (data_type mem) (Store.acc (data0 port) store)).
       - exact (Typed address). }
     exact (IH _ _ _ Updated Run).
Qed.
Lemma add_memory_typed mem written memories :
 List.In (@Smem VarOrder.T mem) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed memories ->
 (forall address, size (written address) = sizeof_fgtyp (data_type mem)) ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed (TE.add (mid mem) written memories).
Proof.
 intros Member Typed Written other Other address.
 case Equal:(mid other == mid mem).
 - have Same:=same_memory_type other mem Other Member (elimT eqP Equal).
   unfold LoCircuit.LoCircuit.get_memory. rewrite TE.Lemmas.find_add_eq; last exact Equal.
   rewrite Same. exact (Written address).
 - unfold LoCircuit.LoCircuit.get_memory. rewrite TE.Lemmas.find_add_neq.
   + exact (Typed other Other address).
   + intro Impossible. change ((mid other == mid mem) = true) in Impossible. rewrite Equal in Impossible. discriminate.
Qed.
Lemma edge_widths known store ss : forall memories reads final final_reads,
 List.incl ss NutCoreModel.lo_module_0_stmts ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed memories ->
 LoCircuit.LoCircuit.edge_memories ss known store memories reads = Some (final,final_reads) ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed final.
Proof.
 induction ss as [|st tail IH]; intros memories reads final final_reads Included Typed Run.
 - cbn [LoCircuit.LoCircuit.edge_memories] in Run. injection Run as Equal Reads. subst final. exact Typed.
 - have Rest : List.incl tail NutCoreModel.lo_module_0_stmts. { intros x Member. apply Included. right. exact Member. }
   have Member:=Included st (or_introl Logic.eq_refl).
   destruct st as [|id typ|r|mem|inst|sink body|sink body|sink|c a b|c cond code]; cbn [LoCircuit.LoCircuit.edge_memories] in Run; try exact (IH _ _ _ _ Rest Typed Run).
   case Ready:(all _ _ && all _ _) in Run; last discriminate.
   case Write:(LoCircuit.LoCircuit.writes _ _ _ _ _)=>[written|] in Run; last discriminate.
   case Read:(LoCircuit.LoCircuit.sample_reads _ _ _ _ _)=>[sampled|] in Run; last discriminate.
   have Memory:=CSRReplayMemoryClockValues.CSRReplayMemoryClockValues.memory_member mem Member.
   have Written:=writes_typed mem store (writer mem) _ [::] written (Typed mem Memory) Write.
   have NextTyped:=add_memory_typed mem written memories Memory Typed Written.
   exact (IH _ _ _ _ Rest NextTyped Run).
Qed.
Theorem actual_memory_widths known store memories reads final final_reads :
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed memories ->
 LoCircuit.LoCircuit.edge_memories NutCoreModel.lo_module_0_stmts known store memories reads = Some (final,final_reads) ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed final.
Proof. intros Typed Run. exact (edge_widths known store _ memories reads final final_reads (List.incl_refl _) Typed Run). Qed.
Print Assumptions actual_memory_types_compatible.
Print Assumptions actual_memory_widths.
End CSRReplayMemoryMapWidths.
