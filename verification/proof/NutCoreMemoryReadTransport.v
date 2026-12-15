From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion SingleBitMemoryRead SettlementActionTransport.
Module NutCoreMemoryReadTransport.





Definition memory_positions := [::54705;54706;54707;54816;54817;54818;54927;54928;54929;55038;55039;55040;55149;55150;55151].
Definition memory_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_54705;lo_module_0_stmt_54706;lo_module_0_stmt_54707;lo_module_0_stmt_54816;lo_module_0_stmt_54817;lo_module_0_stmt_54818;lo_module_0_stmt_54927;lo_module_0_stmt_54928;lo_module_0_stmt_54929;lo_module_0_stmt_55038;lo_module_0_stmt_55039;lo_module_0_stmt_55040;lo_module_0_stmt_55149;lo_module_0_stmt_55150;lo_module_0_stmt_55151].
Lemma actual_memory_selection : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) memory_positions = memory_statements.
Proof. vm_compute. reflexivity. Qed.
Definition memory_statement (st : firrtl.LoCircuit.LoCircuit.stmt) := match st with Smem _ => true | _ => false end.
Lemma all_actual_memories : filter memory_statement lo_module_0_stmts = memory_statements.
Proof. vm_compute. reflexivity. Qed.
Definition depth_two_single_reader (st : firrtl.LoCircuit.LoCircuit.stmt) := match st with
 | Smem mem => (depth mem == 2) && (size (reader mem) == 1)
 | _ => false end.
Lemma memory_shape_certificate : all depth_two_single_reader memory_statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts memory_statements.
Lemma memory_shape mem : List.In (@Smem VarOrder.T mem) memory_statements ->
 depth mem = 2 /\ exists port, reader mem = [::port].
Proof.
 intro Member.
 have Shape := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ memory_shape_certificate Member.
 change ((depth mem == 2) && (size (reader mem) == 1) = true) in Shape.
 move/andP: Shape => [/eqP Depth /eqP Ports].
 split; first exact Depth.
 destruct (reader mem) as [|port tail] eqn:Readers; first discriminate.
 destruct tail as [|other rest]; last discriminate.
 exists port. reflexivity.
Qed.

Theorem actual_memory_read_total mem oldmem oldreads store :
 List.In (@Smem VarOrder.T mem) memory_statements ->
 (forall port, List.In port (reader mem) ->
 size (Store.acc (en port) store) = 1 /\ size (Store.acc (addr port) store) = 1) ->
 exists loaded, firrtl.LoCircuit.LoCircuit.load_reads (reader mem) mem oldmem oldreads store = Some loaded.
Proof.
 intros Member Widths.
 have [Depth [port Ports]] := memory_shape mem Member.
 have InPort : List.In port (reader mem). { rewrite Ports. left. reflexivity. }
 have [En Addr] := Widths port InPort.
 rewrite Ports. exact (NutProof.SingleBitMemoryRead.SingleBitMemoryRead.depth_two_read_succeeds port mem oldmem oldreads store Depth En Addr).
Qed.

Theorem actual_memory_action_transport choices phase path modules memories reads child mem te store target children
 next_store next_types produced next_children :
 List.In (@Smem VarOrder.T mem) memory_statements ->
 (forall port, List.In port (reader mem) ->
 size (Store.acc (en port) target) = 1 /\ size (Store.acc (addr port) target) = 1) ->
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Smem VarOrder.T mem) store te children =
 Some (next_store,next_types,produced,next_children) ->
 exists target_next,
 firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (@Smem VarOrder.T mem) target te children =
 Some (target_next,next_types,produced,next_children).
Proof.
 intros Member Widths Run.
 apply (NutProof.SettlementActionTransport.SettlementActionTransport.memory_transport choices phase path modules memories reads child mem te store target children
 next_store next_types produced next_children).
 - exact (actual_memory_read_total mem (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) memories) reads target Member Widths).
 - exact Run.
Qed.
Print Assumptions actual_memory_read_total.
Print Assumptions actual_memory_action_transport.
End NutCoreMemoryReadTransport.
