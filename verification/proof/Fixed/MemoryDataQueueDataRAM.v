From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone LoInputKeys LoEvalInputs LoSettledMemorySnapshot MemoryEdgeProjection LoMemoryEdgeSnapshot.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot
 CheckerWiring CheckerRoutes MemoryDataBypass MemoryDataQueueMemory MemoryDataQueuePorts MemoryDataQueueEdge MemoryDataQueueDequeue.
Module MemoryDataQueueDataRAM.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Module Q:=MemoryDataQueueMemory.MemoryDataQueueMemory.
Module P:=MemoryDataQueuePorts.MemoryDataQueuePorts.
Module E:=MemoryDataQueueEdge.MemoryDataQueueEdge.
Module X:=MemoryEdgeProjection.MemoryEdgeProjection.
Definition read:=@mk_freader_port VarOrder.T 10948%num 10977%num 10947%num 10946%num.
Definition write:=@mk_fwriter_port VarOrder.T 10945%num 10942%num 10944%num 10943%num 10940%num.
Definition mem:=@mk_fmem VarOrder.T 10993%num (Fuint 64) 1 [::read] [::write] 0 1 undefined.
Definition cell mm:=C.get_memory 10993%num mm [::false].
Definition ref v:=@Eref VarOrder.T v.
Definition rows:=[::
  @Smem VarOrder.T mem;
  @Sfcnct VarOrder.T 10948%num (P.lit false);
  @Sfcnct VarOrder.T 10947%num (P.lit true);
  @Snode VarOrder.T 10941%num (@Evalidif VarOrder.T (ref 10982%num) (ref 10147%num))].
Definition positions := [::91394;91447;91448;91414].
Lemma locations : select positions = rows.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Definition const_wire table base idx v := ~~ KeyTrie.seen v idx && check_wire table base v 1.
Lemma routes : chain S.table S.base regs 1 10944%num 10933%num [::91451] &&
 (chain S.table S.base regs 1 10945%num 10935%num [::91450] &&
 (chain S.table S.base regs 1 10940%num 10927%num [::91454] &&
 (chain S.table S.base regs 64 10942%num 10941%num [::91453] &&
 (chain S.table S.base regs 64 10147%num 9040%num [::92364;92676] &&
 (check_wire S.table S.base 10147%num 64 &&
 (const_wire S.table S.base regs 10948%num && const_wire S.table S.base regs 10947%num)))))).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st rows -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma pending : List.In (@Smem VarOrder.T mem) nut_pending.
Proof.
 unfold nut_pending,C.pending. apply List.filter_In. split; first exact (member _ ltac:(by left)). reflexivity.
Qed.
Definition pre:=take 4 Q.memory_statements.
Definition post:=drop 5 Q.memory_statements.
Lemma split_mem : Q.memory_statements = pre ++ @Smem VarOrder.T mem :: post.
Proof. reflexivity. Qed.
Local Opaque C.pending.
Section Runtime.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states)
 (Run:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous inputs false = Some states).
Local Notation s:=(lane_store view).
Lemma contents :
 cell (C.next_memories (view_state view)) =
 if (Store.acc 10944%num s == [::false]) || (Store.acc 10940%num s == [::false])
 then cell (P.previous_ram previous) else
 if [::false] == Store.acc 10945%num s then C.fit (Fuint 64) (Store.acc 10942%num s)
 else cell (P.previous_ram previous).
Proof.
 have [state [ports [statements [known [Root [Lookup Edge]]]]]] :=
 LoMemoryEdgeSnapshot.LoMemoryEdgeSnapshot.successful_memory_edge choices phase 1 [::lo_module_0] (0%num) [::] previous inputs states Run.
 rewrite (view_root view) in Root. have Eq:=Some_inj Root. subst state.
 rewrite nutcore_top_lookup in Lookup. have Equal := Some_inj Lookup.
 have StmtsEqual := f_equal (fun m:C.modul=>match m with FInmod _ _ ss | FExmod _ _ ss=>ss end) Equal.
 cbn in StmtsEqual. subst statements.
 rewrite X.edge_memories_filter in Edge.
 change (C.edge_memories (filter Q.memory_statement lo_module_0_stmts) known s
    (P.previous_ram previous) (match C.state_at [::] previous with Some t=>C.next_reads t | None=>Store.empty end) =
    Some (C.next_memories (view_state view),C.next_reads (view_state view))) in Edge.
 rewrite Q.all_actual_memories split_mem in Edge.
 have Writes:=X.selected_memory_write pre post mem _ _ _ _ _ _ Logic.eq_refl Logic.eq_refl Edge.
 exact (LoMemoryEdgeSnapshot.LoMemoryEdgeSnapshot.single_writer_contents write mem s _ _ [::] Writes [::false]).
Qed.
Lemma update bit : Store.acc 10982%num s = [::bit] ->
 cell (C.next_memories (view_state view)) =
 if bit then C.fit (Fuint 64) (Store.acc 9040%num s) else cell (P.previous_ram previous).
Proof.
 move=> Gate. have [te Snap]:=E.snapshot view Run.
 have /andP[EN /andP[AD /andP[MS /andP[DA /andP[In /andP[Ty _]]]]]] := routes.
 have [Enable _] := P.writer Snap Q.StoreAddress bit Gate.
 have /andP [AE _]:=N.all_list_member _ _ _ _ P.validated (P.inside Q.StoreAddress).
 rewrite (path_value Snap _ _ _ _ AE) in Enable.
 rewrite contents. unfold lane_store in Gate,Enable |- *.
 rewrite (path_value Snap _ _ _ _ EN).
 change (C.fit (Fuint 1) (Store.acc 10933%num (C.current_values (view_state view))) = [::bit]) in Enable.
 rewrite Enable. destruct bit; last reflexivity.
 have M:=P.when_active Snap Q.StoreAddress 10927%num true ltac:(do 4 right;by left) Gate.
 have K:=P.when_active Snap Q.StoreAddress 10935%num false ltac:(do 3 right;by left) Gate.
 have [_ [word [Eval Sink]]]:= S.nodes Snap 10941%num
   (@Evalidif VarOrder.T (ref 10982%num) (ref 10147%num)) (member _ ltac:(do 3 right;by left)).
 unfold ref in Eval,Sink. cbn [F.formal_value F.formal_value_at] in Eval. rewrite Gate in Eval.
 inversion Eval;subst word. cbn [L.type_of_fexpr] in Sink.
 rewrite (wire Snap _ _ Ty) (path_value Snap _ _ _ _ In) fitted_twice in Sink.
 rewrite (path_value Snap _ _ _ _ MS) M (path_value Snap _ _ _ _ AD) K
   (path_value Snap _ _ _ _ DA) Sink !fitted_twice. reflexivity.
Qed.
Lemma constant v b : List.In (@Sfcnct VarOrder.T v (P.lit b)) rows ->
 const_wire S.table S.base regs v -> Store.acc v s = [::b].
Proof.
 move=> H /andP[Outside Typ]. have [te Snap]:=E.snapshot view Run.
 have [word [Eval V]] := S.connections Snap _ _ (connection_pending _ _ (member _ H) Outside).
 change (Some [::b] = Some word) in Eval. unfold lane_store.
 rewrite V -(Some_inj Eval) (wire Snap _ _ Typ). by destruct b.
Qed.
Lemma old_value : Store.acc 10977%num s = cell (P.previous_ram previous).
Proof.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[A B]]]]]]] := routes.
 have Addr:=constant 10948%num false ltac:(right;by left) A.
 have En:=constant 10947%num true ltac:(do 2 right;by left) B.
 have Valid : C.valid_sample lo_module_0_ports inputs = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _ nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have [executed History] := N.successful_settle_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (view_settle view).
 have Read := LoSettledMemorySnapshot.LoSettledMemorySnapshot.history_async_single_reader
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem read History nut_pending_targets_nodup Disjoint
    pending Logic.eq_refl Logic.eq_refl En.
 change (Store.acc 10977%num s = C.get_memory 10993%num (P.previous_ram previous) (Store.acc 10948%num s)) in Read.
 rewrite Addr in Read. exact Read.
Qed.
End Runtime.
End MemoryDataQueueDataRAM.
