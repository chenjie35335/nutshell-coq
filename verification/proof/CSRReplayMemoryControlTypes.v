From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCoreMemoryReadTransport TypeFlowCertificates KnownStoreWidths.
Module CSRReplayMemoryControlTypes.
Definition initial_types := LoCircuit.LoCircuit.type_env NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts.
Definition controls_typed (st : fstmt VarOrder.T) : bool := match st with
 | Smem mem => (read_latency mem == 0) && all (fun port =>
   (TE.find (en port) initial_types == Some (Fuint 1)) &&
   (TE.find (addr port) initial_types == Some (Fuint 1))) (reader mem)
 | _ => false end.
Lemma actual_control_types : all controls_typed
 NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque initial_types NutCoreModel.lo_module_0_stmts NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
Theorem reader_control_types mem port types :
 List.In (@Smem VarOrder.T mem) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements ->
 List.In port (reader mem) -> TypeFlowCertificates.type_table_agrees initial_types types ->
 read_latency mem = 0 /\ TE.vtyp (en port) types = Fuint 1 /\ TE.vtyp (addr port) types = Fuint 1.
Proof.
 move=>Member Port Agree.
 have Check := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_control_types Member.
 change ((read_latency mem == 0) && all (fun p =>
  (TE.find (en p) initial_types == Some (Fuint 1)) &&
  (TE.find (addr p) initial_types == Some (Fuint 1))) (reader mem) = true) in Check.
 move/andP:Check=>[/eqP Latency Controls].
 have Pair := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Controls Port.
 move/andP:Pair=>[/eqP En /eqP Addr].
 split; first exact Latency. split; [exact (Agree _ _ En)|exact (Agree _ _ Addr)].
Qed.
Theorem ready_control_widths mem types known store :
 List.In (@Smem VarOrder.T mem) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements ->
 TypeFlowCertificates.type_table_agrees initial_types types ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 LoCircuit.LoCircuit.action_ready (@Smem VarOrder.T mem) known = true ->
 forall port, List.In port (reader mem) ->
 size (Store.acc (en port) store) = 1 /\ size (Store.acc (addr port) store) = 1.
Proof.
 move=>Member Agree Typed Ready port Port.
 have [Latency [En Addr]] := reader_control_types mem port types Member Port Agree.
 change (LoCircuit.LoCircuit.read_ready mem known = true) in Ready.
 unfold LoCircuit.LoCircuit.read_ready in Ready. rewrite Latency eqxx in Ready.
 have All := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Ready Port.
 cbn [LoCircuit.LoCircuit.all_known all] in All.
 move/andP:All=>[AddrKnown /andP[EnKnown _]].
 split.
 - apply (KnownStoreWidths.KnownStoreWidths.known_uint_width types known store (en port) 1 Typed); last exact En.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ EnKnown).
 - apply (KnownStoreWidths.KnownStoreWidths.known_uint_width types known store (addr port) 1 Typed); last exact Addr.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ AddrKnown).
Qed.
Theorem actual_ready_read_success mem oldmem oldreads types known store :
 List.In (@Smem VarOrder.T mem) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements ->
 TypeFlowCertificates.type_table_agrees initial_types types ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 LoCircuit.LoCircuit.action_ready (@Smem VarOrder.T mem) known = true ->
 exists loaded, LoCircuit.LoCircuit.load_reads (reader mem) mem oldmem oldreads store = Some loaded.
Proof.
 move=>Member Agree Typed Ready.
 apply NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.actual_memory_read_total; first exact Member.
 exact (ready_control_widths mem types known store Member Agree Typed Ready).
Qed.
Print Assumptions actual_control_types.
Print Assumptions ready_control_widths.
Print Assumptions actual_ready_read_success.
End CSRReplayMemoryControlTypes.
