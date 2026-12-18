From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import LoInputKeys LoMemoryEdgeSnapshot MemoryEdgeProjection.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic MemoryDataQueueMemory.
From NutFixed Require Import TLBAddressQueueMemory.
Module TLBPTECell.
Import TLBAddressQueueMemory.TLBAddressQueueMemory.
Definition position l : nat := match l with
 | Level2 => 91646
 | Level1 => 91562
 | Level0 => 91478
 end.
Definition memory l : fmem VarOrder.T := match l with
 | Level2 => (@mk_fmem VarOrder.T (10781%num) (Fuint 64) 1 [:: (@mk_freader_port VarOrder.T (10735%num) (10765%num) (10734%num) (10733%num))] [:: (@mk_fwriter_port VarOrder.T (10732%num) (10729%num) (10731%num) (10730%num) (10727%num))] 0 1 undefined)
 | Level1 => (@mk_fmem VarOrder.T (10852%num) (Fuint 64) 1 [:: (@mk_freader_port VarOrder.T (10806%num) (10836%num) (10805%num) (10804%num))] [:: (@mk_fwriter_port VarOrder.T (10803%num) (10800%num) (10802%num) (10801%num) (10798%num))] 0 1 undefined)
 | Level0 => (@mk_fmem VarOrder.T (10923%num) (Fuint 64) 1 [:: (@mk_freader_port VarOrder.T (10877%num) (10907%num) (10876%num) (10875%num))] [:: (@mk_fwriter_port VarOrder.T (10874%num) (10871%num) (10873%num) (10872%num) (10869%num))] 0 1 undefined)
 end.
Definition write_port l : fwriter_port VarOrder.T := match l with
 | Level2 => (@mk_fwriter_port VarOrder.T (10732%num) (10729%num) (10731%num) (10730%num) (10727%num))
 | Level1 => (@mk_fwriter_port VarOrder.T (10803%num) (10800%num) (10802%num) (10801%num) (10798%num))
 | Level0 => (@mk_fwriter_port VarOrder.T (10874%num) (10871%num) (10873%num) (10872%num) (10869%num))
 end.
Definition read_port l : freader_port VarOrder.T := match l with
 | Level2 => (@mk_freader_port VarOrder.T (10735%num) (10765%num) (10734%num) (10733%num))
 | Level1 => (@mk_freader_port VarOrder.T (10806%num) (10836%num) (10805%num) (10804%num))
 | Level0 => (@mk_freader_port VarOrder.T (10877%num) (10907%num) (10876%num) (10875%num))
 end.
Definition ram l : VarOrder.T := match l with
 | Level2 => 10765%num
 | Level1 => 10836%num
 | Level0 => 10907%num
 end.
Lemma actual_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (position l) = @Smem VarOrder.T (memory l).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma actual_bound l : position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma actual_member l : List.In (@Smem VarOrder.T (memory l)) lo_module_0_stmts.
Proof. rewrite <-actual_nth. exact (nth_list_member _ _ _ _ (actual_bound l)). Qed.
Lemma memory_pending l : List.In (@Smem VarOrder.T (memory l)) nut_pending.
Proof. unfold nut_pending, LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact (actual_member l).
 - reflexivity.
Qed.
Lemma single_writer l : writer (memory l) = [::write_port l].
Proof. destruct l; reflexivity. Qed.
Lemma single_reader l : reader (memory l) = [::read_port l].
Proof. destruct l; reflexivity. Qed.
Lemma output l : data (read_port l) = ram l.
Proof. destruct l; reflexivity. Qed.
Lemma dtype l : data_type (memory l) = Fuint 64.
Proof. destruct l; reflexivity. Qed.
Lemma latency l : read_latency (memory l) = 0.
Proof. destruct l; reflexivity. Qed.
Theorem actual_writer_contents l store before after :
 LoCircuit.LoCircuit.writes (writer (memory l)) (memory l) store before [::] = Some after ->
 forall address, after address =
 if (Store.acc (en0 (write_port l)) store == [::false]) ||
    (Store.acc (mask (write_port l)) store == [::false]) then before address
 else if address == Store.acc (addr0 (write_port l)) store
      then LoCircuit.LoCircuit.fit (data_type (memory l)) (Store.acc (data0 (write_port l)) store)
      else before address.
Proof.
 rewrite single_writer. exact (LoMemoryEdgeSnapshot.LoMemoryEdgeSnapshot.single_writer_contents
 (write_port l) (memory l) store before after [::]).
Qed.
Local Notation memory_statements := MemoryDataQueueMemory.MemoryDataQueueMemory.memory_statements.
Local Notation memory_statement := MemoryDataQueueMemory.MemoryDataQueueMemory.memory_statement.
Definition table_position l : nat := match l with
 | Level2 => 13
 | Level1 => 10
 | Level0 => 7
 end.
Definition prefix l := take (table_position l) memory_statements.
Definition suffix l := drop (table_position l).+1 memory_statements.
Lemma table_split l : memory_statements = prefix l ++ @Smem VarOrder.T (memory l) :: suffix l.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma before_frame l : all (MemoryEdgeProjection.MemoryEdgeProjection.outside (mid (memory l))) (prefix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma after_frame l : all (MemoryEdgeProjection.MemoryEdgeProjection.outside (mid (memory l))) (suffix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Local Opaque LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Theorem actual_edge_writes l known store memories reads final final_reads :
 LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known store memories reads = Some (final,final_reads) ->
 LoCircuit.LoCircuit.writes (writer (memory l)) (memory l) store
 (LoCircuit.LoCircuit.get_memory (mid (memory l)) memories) [::] =
 Some (LoCircuit.LoCircuit.get_memory (mid (memory l)) final).
Proof.
 move=> Run. rewrite MemoryEdgeProjection.MemoryEdgeProjection.edge_memories_filter in Run.
 change (LoCircuit.LoCircuit.edge_memories (filter memory_statement lo_module_0_stmts)
 known store memories reads = Some (final,final_reads)) in Run.
 rewrite MemoryDataQueueMemory.MemoryDataQueueMemory.all_actual_memories (table_split l) in Run.
 exact (MemoryEdgeProjection.MemoryEdgeProjection.selected_memory_write (prefix l) (suffix l)
 (memory l) known store memories reads final final_reads (before_frame l) (after_frame l) Run).
Qed.
Theorem successful_queue_memory_write l choices phase previous inputs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::]
 previous inputs false = Some states ->
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 LoCircuit.LoCircuit.writes (writer (memory l)) (memory l) (LoCircuit.LoCircuit.current_values state)
 (LoCircuit.LoCircuit.get_memory (mid (memory l))
 (match LoCircuit.LoCircuit.state_at [::] previous with Some prev=>LoCircuit.LoCircuit.next_memories prev
  |None=>LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)) [::] =
 Some (LoCircuit.LoCircuit.get_memory (mid (memory l)) (LoCircuit.LoCircuit.next_memories state)).
Proof.
 move=> Run.
 have [state [ports [statements [known [Root [Lookup Edge]]]]]] :=
 LoMemoryEdgeSnapshot.LoMemoryEdgeSnapshot.successful_memory_edge choices phase 1 [::lo_module_0]
 0%num [::] previous inputs states Run.
 have LookupTop : LoCircuit.LoCircuit.find_module 0%num [::lo_module_0] = Some lo_module_0 by reflexivity.
 rewrite LookupTop in Lookup. have Equal := Some_inj Lookup.
 have StmtsEqual := f_equal (fun m:LoCircuit.LoCircuit.modul=>match m with FInmod _ _ ss | FExmod _ _ ss=>ss end) Equal.
 cbn in StmtsEqual. subst statements.
 exists state. split; first exact Root.
 exact (actual_edge_writes l _ _ _ _ _ _ Edge).
Qed.
End TLBPTECell.
Print Assumptions TLBPTECell.actual_edge_writes.
Print Assumptions TLBPTECell.successful_queue_memory_write.

From NutProof Require Import ParameterizedRFTransitionCone LoEvalInputs LoSettledMemorySnapshot.
From NutFixed Require Import TLBExecution CheckerRows CheckerSnapshot CheckerWiring.
Import TLBAddressQueueMemory.TLBAddressQueueMemory.
Module TLBPTEPorts.
Import CheckerRows.CheckerRows TLBPTECell.
Definition fields := [::Level2;Level1;Level0].
Lemma inside f : List.In f fields.
Proof. destruct f; cbn [fields List.In];tauto. Qed.
Definition fire f : VarOrder.T := match f with
 | Level2 => 10770%num
 | Level1 => 10841%num
 | Level0 => 10912%num
 end.
Definition ena f : VarOrder.T := match f with
 | Level2 => 10720%num
 | Level1 => 10791%num
 | Level0 => 10862%num
 end.
Definition key f : VarOrder.T := match f with
 | Level2 => 10722%num
 | Level1 => 10793%num
 | Level0 => 10864%num
 end.
Definition allow f : VarOrder.T := match f with
 | Level2 => 10714%num
 | Level1 => 10785%num
 | Level0 => 10856%num
 end.
Definition payload f : VarOrder.T := match f with
 | Level2 => 10728%num
 | Level1 => 10799%num
 | Level0 => 10870%num
 end.
Definition incoming f : VarOrder.T := match f with
 | Level2 => 10120%num
 | Level1 => 10129%num
 | Level0 => 10138%num
 end.
Definition start f : nat := match f with
 | Level2 => 91699
 | Level1 => 91615
 | Level0 => 91531
 end.
Definition addr_pos f : nat := match f with
 | Level2 => 91661
 | Level1 => 91577
 | Level0 => 91493
 end.
Definition incoming_pos f : nat := match f with
 | Level2 => 92385
 | Level1 => 92378
 | Level0 => 92371
 end.
Definition fire_source f : VarOrder.T := match f with
 | Level2 => 10775%num
 | Level1 => 10846%num
 | Level0 => 10917%num
 end.
Definition positions f :=
 let p := start f in let q := addr_pos f in [::p;(p+1);(q+2);q;(q+3);(q+5)].
Definition lit b := @Econst VarOrder.T (Fuint 1) [::b].
Definition ref v := @Eref VarOrder.T v.
Definition at_write f v body := @Snode VarOrder.T v (@Evalidif VarOrder.T (ref (fire f)) body).
Definition rows f :=
 [::@Sfcnct VarOrder.T (addr (read_port f)) (lit false);
    @Sfcnct VarOrder.T (en (read_port f)) (lit true);
    @Snode VarOrder.T (ena f) (@Emux VarOrder.T (ref (fire f)) (lit true) (lit false));
    at_write f (key f) (lit false); at_write f (allow f) (lit true);
    at_write f (payload f) (ref (incoming f))].
Definition incoming_links f := [::incoming_pos f;92679;93337;93015;94195;102461;101713;99304;98519].
Definition incoming_wires table base idx f :=
 chain table base idx 64 (incoming f) 4275%num (incoming_links f) &&
 (check_wire table base (incoming f) 64 && check_wire table base (ram f) 64).
Lemma incoming_validated : all (incoming_wires S.table S.base regs) fields.
Proof. vm_compute. reflexivity. Qed.
Definition wires table base idx f :=
 let p := start f in let w := write_port f in let r := read_port f in
 chain table base idx 1 (en0 w) (ena f) [::p+4] &&
 (chain table base idx 1 (addr0 w) (key f) [::p+3] &&
 (chain table base idx 1 (mask w) (allow f) [::p+7] &&
 (chain table base idx 64 (data0 w) (payload f) [::p+6] &&
 ((~~ KeyTrie.seen (addr r) idx && check_wire table base (addr r) 1) &&
 (~~ KeyTrie.seen (en r) idx && check_wire table base (en r) 1))))).
Lemma validated : all (wires S.table S.base regs) fields.
Proof. vm_compute. reflexivity. Qed.
Lemma locations : select (flatten (map positions fields)) = flatten (map rows fields).
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n := size lo_module_0_stmts in all (fun i=>i<n) (flatten (map positions fields)).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table TE.vtyp.
Lemma member f x : List.In x (rows f) -> List.In x lo_module_0_stmts.
Proof.
 move=> M. apply (selected_nth_member (@Sskip VarOrder.T) _ (flatten (map positions fields))).
 - move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
 - change (List.In x (select (flatten (map positions fields)))). rewrite locations.
   destruct f; cbn [map flatten fields]; repeat (apply List.in_or_app; first [left;exact M | right]).
   all: exact M.
Qed.
Lemma memory_pending f : List.In (@Smem VarOrder.T (memory f)) (C.pending lo_module_0_stmts).
Proof. unfold C.pending. apply List.filter_In. split; first exact (actual_member f).
 by destruct f.
Qed.
Definition cell f memories := C.get_memory (mid (memory f)) memories [::false].
Definition previous_ram prev := match C.state_at [::] prev with
 | Some prior => C.next_memories prior | None => C.initial_memories lo_module_0_stmts end.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma constant f v b : List.In (@Sfcnct VarOrder.T v (lit b)) (rows f) ->
 ~~ KeyTrie.seen v regs && check_wire S.table S.base v 1 -> Store.acc v s = [::b].
Proof.
 move=> H /andP[Outside Typ].
 have [word [E V]] := S.connections snap _ _ (connection_pending _ _ (member f _ H) Outside).
 change (Some [::b] = Some word) in E. rewrite V -(Some_inj E) (wire snap _ _ Typ).
 by destruct b.
Qed.
Lemma when_active f v b : List.In (at_write f v (lit b)) (rows f) ->
 is_zero (Store.acc (fire f) s) = false -> Store.acc v s = [::b].
Proof.
 move=> H Gate. unfold at_write,lit,ref in H.
 have [_ [word [E V]]] := S.nodes snap _ _ (member f _ H).
 cbn [F.formal_value F.formal_value_at] in E. rewrite Gate in E.
 inversion E; subst word. rewrite V. by destruct b.
Qed.
Lemma writer f bit : is_zero (Store.acc (fire f) s) = ~~bit ->
 Store.acc (en0 (write_port f)) s = [::bit] /\
 (bit = true -> Store.acc (mask (write_port f)) s = [::true] /\
 Store.acc (addr0 (write_port f)) s = [::false] /\
 Store.acc (data0 (write_port f)) s =
 C.fit (Fuint (64)) (Store.acc (4275%num) s)).
Proof.
 move=> Gate.
 have /andP [EN /andP [AD /andP [MS /andP [DA _]]]] := N.all_list_member _ _ _ _ validated (inside f).
 have /andP [Chain /andP [In _]] := N.all_list_member _ _ _ _ incoming_validated (inside f).
 split.
 - have [_ [word [E V]]] := S.nodes snap (ena f)
     (@Emux VarOrder.T (ref (fire f)) (lit true) (lit false)) (member f _ ltac:(do 2 right;by left)).
   unfold ref,lit in E,V.
   cbn [F.formal_value F.formal_value_at L.type_of_fexpr] in E. rewrite Gate in E.
   rewrite (path_value snap _ _ _ _ EN). destruct bit; inversion E; subst word; by rewrite V.
 - move=> Active. subst bit.
   have Mask := when_active f (allow f) true ltac:(do 4 right;by left) Gate.
   have Key := when_active f (key f) false ltac:(do 3 right;by left) Gate.
   have [_ [word [E V]]] := S.nodes snap (payload f)
     (@Evalidif VarOrder.T (ref (fire f)) (ref (incoming f))) (member f _ ltac:(do 5 right;by left)).
   unfold ref in E,V. cbn [F.formal_value F.formal_value_at] in E. rewrite Gate in E.
   inversion E; subst word. cbn [L.type_of_fexpr] in V.
   rewrite (wire snap _ _ In) (path_value snap _ _ _ _ Chain) fitted_twice in V.
   rewrite (path_value snap _ _ _ _ MS) Mask (path_value snap _ _ _ _ AD) Key
     (path_value snap _ _ _ _ DA) V fitted_twice. by split; last split.
Qed.
Lemma reader f : Store.acc (addr (read_port f)) s = [::false] /\ Store.acc (en (read_port f)) s = [::true].
Proof.
 have /andP [_ /andP [_ /andP [_ /andP [_ /andP [AD EN]]]]] := N.all_list_member _ _ _ _ validated (inside f).
 exact (conj (constant f _ false ltac:(by left) AD) (constant f _ true ltac:(right;by left) EN)).
Qed.
End Runtime.
End TLBPTEPorts.

Print Assumptions TLBPTEPorts.writer.
Print Assumptions TLBPTEPorts.reader.
Module TLBPTEEdge.
Import CheckerRows.CheckerRows TLBPTECell TLBPTEPorts.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Runtime.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states)
 (Run:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous inputs false = Some states).
Local Notation s := (lane_store view).
Lemma snapshot : exists te, S.snapshot choices phase states (view_state view) te.
Proof.
 have [state [te Snap]] := S.evaluated _ _ _ _ _ _ Run.
 have Root:= S.root Snap. rewrite (view_root view) in Root.
 have Eq:=Some_inj Root. subst state. by exists te.
Qed.
(* Projection of the physical writer, including its enable and mask.
   A disabled validif is never evaluated as a payload. *)
Lemma update f bit : is_zero (Store.acc (fire f) s) = ~~bit ->
 cell f (C.next_memories (view_state view)) =
 if bit then C.fit (Fuint (64)) (Store.acc (4275%num) s)
 else cell f (previous_ram previous).
Proof.
 move=> Gate. have [te Snap] := snapshot.
 have [state [Root Writes]] := successful_queue_memory_write f _ _ _ _ _ Run.
 rewrite (view_root view) in Root. have Eq:=Some_inj Root. subst state.
 have Contents := actual_writer_contents f s _ _ Writes [::false].
 have [Enable Active] := TLBPTEPorts.writer Snap f bit Gate.
 destruct bit.
 - have [Mask [Address Data]] := Active Logic.eq_refl.
   rewrite Enable Mask Address Data dtype fitted_twice in Contents. exact Contents.
 - rewrite Enable in Contents. exact Contents.
Qed.
(* Read latency zero selects the prior memory even if another write
   occurs at this edge. *)
Lemma old_value f : Store.acc (ram f) s = cell f (previous_ram previous).
Proof.
 have [te Snap] := snapshot. have [Addr En] := TLBPTEPorts.reader Snap f.
 have Valid : C.valid_sample lo_module_0_ports inputs = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _ nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have [executed History] := N.successful_settle_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (view_settle view).
 have Latency : read_latency (memory f) = 0 by destruct f.
 have Read := LoSettledMemorySnapshot.LoSettledMemorySnapshot.history_async_single_reader
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History nut_pending_targets_nodup Disjoint
    (memory_pending f) (single_reader f) Latency En.
 rewrite (output f) Addr in Read. exact Read.
Qed.
End Runtime.
End TLBPTEEdge.
Print Assumptions TLBPTEEdge.update.
Print Assumptions TLBPTEEdge.old_value.
