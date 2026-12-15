From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCoreMemoryReadTransport TypeFlowCertificates X0ConnectionEquations CSRReplayMemoryControlTypes CSRReplayMemoryClockBindings CSRReplayWriteClockGuard.
Module CSRReplayMemoryClockValues.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.rows CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types LoCircuit.LoCircuit.pending.
Lemma row_values choices phase path types store row :
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 (forall sink body, List.In (@Snode VarOrder.T sink body) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) -> LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path types store sink body) ->
 (forall sink body, List.In (@Sfcnct VarOrder.T sink body) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) -> X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase path types store sink body) ->
 (forall r, List.In (@Sreg VarOrder.T r) NutCoreModel.lo_module_0_stmts -> Store.acc (clock r) store = [::true]) ->
 List.In row CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.rows ->
 Store.acc (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.read_clock row) store = [::true] /\
 (Store.acc (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.enable_port row) store = [::true] -> Store.acc (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.write_clock row) store = [::true]).
Proof.
 intros Types Nodes Connections Clocks Member.
 have Pending:=CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.row_pending row Member.
 have [Fields [_ [r [Register Clock]]]]:=CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.row_metadata row Member.
 have Parent:=Clocks r Register. rewrite Clock in Parent.
 have EnType:=Types _ _ (Fields (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.enable_port row) (Fuint 1) (or_introl Logic.eq_refl)).
 have WriteType:=Types _ _ (Fields (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.write_clock row) Fclock (or_intror (or_introl Logic.eq_refl))).
 have ReadType:=Types _ _ (Fields (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.read_clock row) Fclock (or_intror (or_intror (or_introl Logic.eq_refl)))).
 have ParentType:=Types _ _ (Fields (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.parent_clock row) Fclock (or_intror (or_intror (or_intror (or_introl Logic.eq_refl))))).
 have EnNode:=Nodes _ _ (Pending _ (or_introl Logic.eq_refl)).
 have ClockNode:=Nodes _ _ (Pending _ (or_intror (or_introl Logic.eq_refl))).
 have EnPort:=Connections _ _ (Pending _ (or_intror (or_intror (or_introl Logic.eq_refl)))).
 have ClockPort:=Connections _ _ (Pending _ (or_intror (or_intror (or_intror (or_introl Logic.eq_refl))))).
 have ReadPort:=Connections _ _ (Pending _ (or_intror (or_intror (or_intror (or_intror (or_introl Logic.eq_refl)))))).
 split.
 - have Value:=CSRReplayWriteClockGuard.CSRReplayWriteClockGuard.reference_value choices phase path types store (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.read_clock row) (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.parent_clock row) ReadPort.
   rewrite Value ReadType Parent. reflexivity.
 - exact (CSRReplayWriteClockGuard.CSRReplayWriteClockGuard.enabled_clock choices phase path types store (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.guard row) (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.enable_node row) (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.clock_node row) (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.parent_clock row) (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.enable_port row) (CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.write_clock row) EnNode ClockNode EnPort ClockPort EnType WriteType ParentType Parent).
Qed.
Lemma memory_member mem : List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts -> List.In (@Smem VarOrder.T mem) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
Proof. intro Member. rewrite <- NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.all_actual_memories. apply List.filter_In. split; [exact Member|reflexivity]. Qed.
Lemma reader_row mem port : List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts -> List.In port (reader mem) -> exists row, List.In row CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.rows /\ CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.read_clock row = clk port.
Proof.
 intros Member Port.
 have InReaders : List.In (clk port) (List.flat_map (fun st => match st with Smem m => map (@clk VarOrder.T) (reader m) | _ => [::] end) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements).
 { apply List.in_flat_map. exists (@Smem VarOrder.T mem). split; first exact (memory_member mem Member). cbn. exact (List.in_map (@clk VarOrder.T) _ port Port). }
 rewrite <- CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.actual_reader_coverage in InReaders. apply List.in_map_iff in InReaders. destruct InReaders as [row [Equal InRows]]. exists row. exact (conj InRows Equal).
Qed.
Lemma writer_row mem port : List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts -> List.In port (writer mem) -> exists row, List.In row CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.rows /\ CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.enable_port row = en0 port /\ CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.write_clock row = clk0 port.
Proof.
 intros Member Port.
 have InWriters : List.In (en0 port,clk0 port) (List.flat_map (fun st => match st with Smem m => map (fun p => (en0 p,clk0 p)) (writer m) | _ => [::] end) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements).
 { apply List.in_flat_map. exists (@Smem VarOrder.T mem). split; first exact (memory_member mem Member). cbn. exact (List.in_map (fun p => (en0 p,clk0 p)) _ port Port). }
 rewrite <- CSRReplayMemoryClockBindings.CSRReplayMemoryClockBindings.actual_writer_coverage in InWriters. apply List.in_map_iff in InWriters. destruct InWriters as [row [Equal InRows]]. injection Equal as En Clock. exists row. exact (conj InRows (conj En Clock)).
Qed.
Theorem actual_memory_clocks choices phase path types store :
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 (forall sink body, List.In (@Snode VarOrder.T sink body) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) -> LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path types store sink body) ->
 (forall sink body, List.In (@Sfcnct VarOrder.T sink body) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) -> X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase path types store sink body) ->
 (forall r, List.In (@Sreg VarOrder.T r) NutCoreModel.lo_module_0_stmts -> Store.acc (clock r) store = [::true]) ->
 forall mem, List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts ->
 (forall port, List.In port (reader mem) -> Store.acc (clk port) store = [::true]) /\
 (forall port, List.In port (writer mem) -> Store.acc (en0 port) store = [::true] -> Store.acc (clk0 port) store = [::true]).
Proof.
 intros Types Nodes Connections Clocks mem Member. split.
 - intros port Port. have [row [InRows Equal]]:=reader_row mem port Member Port.
   have [Read _]:=row_values choices phase path types store row Types Nodes Connections Clocks InRows. rewrite Equal in Read. exact Read.
 - intros port Port Enabled. have [row [InRows [En Clock]]]:=writer_row mem port Member Port.
   have [_ Write]:=row_values choices phase path types store row Types Nodes Connections Clocks InRows.
   rewrite En Clock in Write. exact (Write Enabled).
Qed.
Print Assumptions actual_memory_clocks.
End CSRReplayMemoryClockValues.
