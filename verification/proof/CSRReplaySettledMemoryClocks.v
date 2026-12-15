From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCoreStatic X0ConnectionEquations CSRReplayMemoryControlTypes CSRReplayInitialTypeInvariant CSRReplayCompleteTypeWitness CSRReplaySettledRegisterActions CSRReplaySettledClocks CSRReplayMemoryClockValues.
Module CSRReplaySettledMemoryClocks.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreStatic.nut_initial_known LoCircuit.LoCircuit.pending CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Theorem actual_memory_clocks choices phase path modules memories reads child fuel store children final_store final_types final_known final_children :
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) NutCoreStatic.nut_initial_known store CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types children = Some (final_store,final_types,final_known,final_children) ->
 Store.acc 60%num store = [::true] ->
 forall mem, List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts ->
 (forall port, List.In port (reader mem) -> Store.acc (clk port) final_store = [::true]) /\
 (forall port, List.In port (writer mem) -> Store.acc (en0 port) final_store = [::true] -> Store.acc (clk0 port) final_store = [::true]).
Proof.
 intros Run Input.
 have Types:=CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.settle_keeps_initial_types choices phase path modules memories reads child fuel _ NutCoreStatic.nut_initial_known store _ children final_store final_types final_known final_children CSRReplaySettledRegisterActions.CSRReplaySettledRegisterActions.pending_actual CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.initial_types_reflexive Run.
 have Nodes:=LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations choices phase path modules memories reads child fuel _ NutCoreStatic.nut_initial_known store _ children final_store final_types final_known final_children Run NutCoreStatic.nut_pending_targets_nodup NutCoreStatic.nut_pending_targets_disjoint_initial_known.
 have Connections:=X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations choices phase path modules memories reads child fuel _ NutCoreStatic.nut_initial_known store _ children final_store final_types final_known final_children Run NutCoreStatic.nut_pending_targets_nodup NutCoreStatic.nut_pending_targets_disjoint_initial_known.
 have Clocks:=CSRReplaySettledClocks.CSRReplaySettledClocks.actual_settled_clocks choices phase path modules memories reads child fuel store _ children final_store final_types final_known final_children Types Run Input.
 exact (CSRReplayMemoryClockValues.CSRReplayMemoryClockValues.actual_memory_clocks choices phase path final_types final_store Types Nodes Connections Clocks).
Qed.
Print Assumptions actual_memory_clocks.
End CSRReplaySettledMemoryClocks.
