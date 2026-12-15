From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreMemoryReadTransport KnownStoreWidths.
Module CSRReplayStaticMemoryAction.
Definition checked_reader_types (mem : fmem VarOrder.T) types :=
 (read_latency mem == 0) && all (fun port =>
  (TE.vtyp (en port) types == Fuint 1) &&
  (TE.vtyp (addr port) types == Fuint 1) &&
  (TE.vtyp (data port) types == data_type mem)) (reader mem).
Theorem ready_reader_widths mem types known store :
 checked_reader_types mem types = true ->
 LoCircuit.LoCircuit.action_ready (@Smem VarOrder.T mem) known = true ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 forall port, List.In port (reader mem) ->
 size (Store.acc (en port) store) = 1 /\ size (Store.acc (addr port) store) = 1.
Proof.
 rewrite /checked_reader_types. move/andP=>[/eqP Latency Check] Ready Typed port Port.
 have Pair := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Port.
 move/andP:Pair=>[/andP[/eqP En /eqP Addr] _].
 change (LoCircuit.LoCircuit.read_ready mem known = true) in Ready.
 rewrite /LoCircuit.LoCircuit.read_ready Latency eqxx in Ready.
 have Known := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Ready Port.
 cbn [LoCircuit.LoCircuit.all_known all] in Known.
 move/andP:Known=>[AddrKnown /andP[EnKnown _]].
 split.
 - apply (KnownStoreWidths.KnownStoreWidths.known_uint_width types known store (en port) 1 Typed); last exact En.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ EnKnown).
 - apply (KnownStoreWidths.KnownStoreWidths.known_uint_width types known store (addr port) 1 Typed); last exact Addr.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ AddrKnown).
Qed.
Theorem actual_memory_action_success choices phase path modules memories reads child mem types known store children :
 List.In (@Smem VarOrder.T mem) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements ->
 checked_reader_types mem types = true ->
 LoCircuit.LoCircuit.action_ready (@Smem VarOrder.T mem) known = true ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 (forall address, size (LoCircuit.LoCircuit.get_memory (mid mem) memories address) = sizeof_fgtyp (data_type mem)) ->
 exists next_store,
 LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child
  (@Smem VarOrder.T mem) store types children =
  Some (next_store,types,LoCircuit.LoCircuit.read_ids mem,children) /\
 KnownStoreWidths.KnownStoreWidths.typed_known types (LoCircuit.LoCircuit.read_ids mem ++ known) next_store.
Proof.
 move=>Member Check Ready Typed Words.
 have [loaded Load] := NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.actual_memory_read_total
  mem (LoCircuit.LoCircuit.get_memory (mid mem) memories) reads store Member
  (ready_reader_widths mem types known store Check Ready Typed).
 have Step : LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child
  (@Smem VarOrder.T mem) store types children = Some (loaded,types,LoCircuit.LoCircuit.read_ids mem,children).
 { cbn [LoFormalCircuit.LoFormalCircuit.settle_action]. rewrite Load. reflexivity. }
 exists loaded. split; first exact Step.
 have [_ [port Ports]] := NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_shape mem Member.
 have Reader : List.In port (reader mem). { rewrite Ports. left; reflexivity. }
 move/andP:Check=>[/eqP Latency Check].
 have Pair := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Reader.
 move/andP:Pair=>[_ /eqP Data].
 exact (KnownStoreWidths.KnownStoreWidths.async_memory_action_preserves choices phase path modules memories reads child
  mem port types known store children loaded types (LoCircuit.LoCircuit.read_ids mem) children
  Ports Latency Data Words Typed Step).
Qed.
Print Assumptions ready_reader_widths.
Print Assumptions actual_memory_action_success.
End CSRReplayStaticMemoryAction.
