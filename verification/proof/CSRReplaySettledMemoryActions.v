From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require NutCoreModel NutCoreStatic KnownStoreWidths CSRReplayStaticInitial128 CSRReplayStaticAction CSRReplayMemoryControlTypes CSRReplayInitialTypeInvariant CSRReplayCompleteTypeWitness CSRReplaySettledRegisterActions CSRReplaySettlementWidths CSRReplayMemoryEdgeReadiness CSRReplaySettledMemoryClocks CSRReplayMemoryEdgeSuccess.
Module CSRReplaySettledMemoryActions.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreStatic.nut_initial_known CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types LoCircuit.LoCircuit.pending.
Theorem actual_memory_actions choices phase path modules memories reads child fuel store children final_store final_types final_known final_children :
 KnownStoreWidths.KnownStoreWidths.typed_known CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types NutCoreStatic.nut_initial_known store ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed memories ->
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) NutCoreStatic.nut_initial_known store CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types children = Some (final_store,final_types,final_known,final_children) ->
 Store.acc 60%num store = [::true] ->
 exists next_memories next_reads, LoCircuit.LoCircuit.edge_memories NutCoreModel.lo_module_0_stmts final_known final_store memories reads = Some (next_memories,next_reads).
Proof.
 intros Typed Memories Run Input.
 have Types:=CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.settle_keeps_initial_types choices phase path modules memories reads child fuel _ NutCoreStatic.nut_initial_known store _ children final_store final_types final_known final_children CSRReplaySettledRegisterActions.CSRReplaySettledRegisterActions.pending_actual CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.initial_types_reflexive Run.
 have FinalTyped:=CSRReplaySettlementWidths.CSRReplaySettlementWidths.actual_settlement_typed choices phase path modules memories reads child fuel _ store _ children final_store final_types final_known final_children CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.initial_types_reflexive Typed Memories Run.
 have Seed : List.incl CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known NutCoreStatic.nut_initial_known.
 { rewrite CSRReplaySettledRegisterActions.CSRReplaySettledRegisterActions.initial_known_same. exact (List.incl_refl _). }
 have Ready:=CSRReplayMemoryEdgeReadiness.CSRReplayMemoryEdgeReadiness.actual_edge_ready choices phase path modules memories reads child fuel _ store _ children final_store final_types final_known final_children Seed Run.
 have Clocks:=CSRReplaySettledMemoryClocks.CSRReplaySettledMemoryClocks.actual_memory_clocks choices phase path modules memories reads child fuel store children final_store final_types final_known final_children Run Input.
 exact (CSRReplayMemoryEdgeSuccess.CSRReplayMemoryEdgeSuccess.actual_memory_edges final_types final_known final_store Types FinalTyped Ready Clocks _ memories reads (List.incl_refl _)).
Qed.
Print Assumptions actual_memory_actions.
End CSRReplaySettledMemoryActions.
