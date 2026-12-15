From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require NutCoreModel KnownStoreWidths TypeFlowCertificates MemoryEdgeProjection CSRReplayMemoryControlTypes CSRReplayMemoryEdgeTypes CSRReplayMemoryEdgeReadiness CSRReplayMemoryEdgeWidths CSRReplayGuardedMemoryWrite CSRReplaySingleMemoryEdge.
Module CSRReplayMemoryEdgeSuccess.
Lemma size_one (A : Type) (xs : seq A) : size xs = 1 -> exists x, xs = [::x].
Proof. destruct xs as [|head tail]; first discriminate. destruct tail as [|next rest]; last discriminate. intros _. exists head. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Theorem actual_memory_one mem types known store memories reads :
 List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 all (fun port => LoCircuit.LoCircuit.all_known (CSRReplayMemoryEdgeReadiness.CSRReplayMemoryEdgeReadiness.writer_fields port) known) (writer mem) && all (fun port => LoCircuit.LoCircuit.all_known (CSRReplayMemoryEdgeReadiness.CSRReplayMemoryEdgeReadiness.reader_fields port) known) (reader mem) = true ->
 (forall port, List.In port (reader mem) -> Store.acc (clk port) store = [::true]) ->
 (forall port, List.In port (writer mem) -> Store.acc (en0 port) store = [::true] -> Store.acc (clk0 port) store = [::true]) ->
 exists next_memories next_reads, LoCircuit.LoCircuit.edge_memories [::@Smem VarOrder.T mem] known store memories reads = Some (next_memories,next_reads).
Proof.
 intros Member Initial Typed Ready ReaderClock WriterClock.
 have Shape:=CSRReplayMemoryEdgeTypes.CSRReplayMemoryEdgeTypes.actual_memory_edge_shape mem Member.
 move/andP:Shape=>[/andP[/andP[/andP[/eqP Depth /eqP WriterLength] /eqP ReaderLength] _] _].
 have [w Writers]:=size_one _ (writer mem) WriterLength.
 have [r Readers]:=size_one _ (reader mem) ReaderLength.
 have Writer : List.In w (writer mem). { rewrite Writers. left. reflexivity. }
 have Reader : List.In r (reader mem). { rewrite Readers. left. reflexivity. }
 move/andP:Ready=>[WriterKnown ReaderKnown].
 have [Enable [Mask Address]]:=CSRReplayMemoryEdgeWidths.CSRReplayMemoryEdgeWidths.writer_widths mem w types known store Member Writer Initial Typed (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ WriterKnown Writer).
 have [ReadEnable ReadAddress]:=CSRReplayMemoryEdgeWidths.CSRReplayMemoryEdgeWidths.reader_widths mem r types known store Member Reader Initial Typed (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReaderKnown Reader).
 have [written Wrote]:=CSRReplayGuardedMemoryWrite.CSRReplayGuardedMemoryWrite.guarded_write_total w mem store (LoCircuit.LoCircuit.get_memory (mid mem) memories) Depth Enable Mask Address (WriterClock w Writer).
 have [sampled Sampled]:=CSRReplaySingleMemoryEdge.CSRReplaySingleMemoryEdge.single_sample_total r mem store (LoCircuit.LoCircuit.get_memory (mid mem) memories) reads Depth ReadEnable ReadAddress (ReaderClock r Reader).
 exists (TE.add (mid mem) written memories),sampled.
 unfold CSRReplayMemoryEdgeReadiness.CSRReplayMemoryEdgeReadiness.writer_fields in WriterKnown. unfold CSRReplayMemoryEdgeReadiness.CSRReplayMemoryEdgeReadiness.reader_fields in ReaderKnown.
 cbn [LoCircuit.LoCircuit.edge_memories]. rewrite WriterKnown ReaderKnown. cbn [andb]. rewrite Writers Readers Wrote Sampled. reflexivity.
Qed.
Theorem actual_memory_edges types known store :
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 (forall mem, List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts -> all (fun port => LoCircuit.LoCircuit.all_known (CSRReplayMemoryEdgeReadiness.CSRReplayMemoryEdgeReadiness.writer_fields port) known) (writer mem) && all (fun port => LoCircuit.LoCircuit.all_known (CSRReplayMemoryEdgeReadiness.CSRReplayMemoryEdgeReadiness.reader_fields port) known) (reader mem) = true) ->
 (forall mem, List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts -> (forall port, List.In port (reader mem) -> Store.acc (clk port) store = [::true]) /\ (forall port, List.In port (writer mem) -> Store.acc (en0 port) store = [::true] -> Store.acc (clk0 port) store = [::true])) ->
 forall ss memories reads, List.incl ss NutCoreModel.lo_module_0_stmts -> exists next_memories next_reads, LoCircuit.LoCircuit.edge_memories ss known store memories reads = Some (next_memories,next_reads).
Proof.
 intros Initial Typed Ready Clocks. induction ss as [|st tail IH]; intros memories reads Included.
 - exists memories,reads. reflexivity.
 - have Rest : List.incl tail NutCoreModel.lo_module_0_stmts. { intros x Member. apply Included. right. exact Member. }
   have Member:=Included st (or_introl Logic.eq_refl).
   destruct st as [|id typ|r|mem|inst|sink body|sink body|sink|c a b|c cond code]; try exact (IH memories reads Rest).
   have [ReaderClock WriterClock]:=Clocks mem Member.
   have [middle [sampled Step]]:=actual_memory_one mem types known store memories reads Member Initial Typed (Ready mem Member) ReaderClock WriterClock.
   have [final [final_reads Tail]]:=IH middle sampled Rest. exists final,final_reads.
   change (LoCircuit.LoCircuit.edge_memories ([::@Smem VarOrder.T mem]++tail) known store memories reads = Some (final,final_reads)).
   rewrite MemoryEdgeProjection.MemoryEdgeProjection.edge_memories_app Step. exact Tail.
Qed.
Print Assumptions actual_memory_edges.
End CSRReplayMemoryEdgeSuccess.
