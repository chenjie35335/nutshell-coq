From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCoreMemoryReadTransport CSRReplayMemoryControlTypes.
Module CSRReplayMemoryEdgeTypes.
Definition one_bit id := sizeof_fgtyp (TE.vtyp id CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types) == 1.
Definition memory_edge_shape st := match st with Smem mem =>
 (depth mem == 2) && (size (writer mem) == 1) && (size (reader mem) == 1) &&
 all (fun port => all one_bit [::addr0 port; en0 port; mask port; clk0 port]) (writer mem) &&
 all (fun port => all one_bit [::addr port; en port; clk port]) (reader mem)
 | _ => false end.
Lemma actual_edge_shapes : all memory_edge_shape NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
Theorem actual_memory_edge_shape mem : List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts ->
 memory_edge_shape (@Smem VarOrder.T mem) = true.
Proof.
 intro Member. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_edge_shapes).
 rewrite <- NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.all_actual_memories. apply List.filter_In. split; [exact Member|reflexivity].
Qed.
Print Assumptions actual_edge_shapes.
Print Assumptions actual_memory_edge_shape.
End CSRReplayMemoryEdgeTypes.
