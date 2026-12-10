From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMemoryStoresAddress MemoryCanonicalAddress39 MemoryZeroStoreInstruction DUTImmediatePayloadFormats.
Module MemoryStoreAddressFourEventSupport.
Definition virtual_address store:=LoCircuit.LoCircuit.fit(Fuint 64)
 (LoFirrtl.addB_ext(Store.acc 20102%num store)(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num store))).
(* This is a semantic condition on the final compared event only. Earlier
   addresses, translation state, CSR operations and stalls are unrestricted here. *)
Definition ordinary_event store:Prop:=exists size,
 size<4 /\ MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern size(Store.acc 14936%num store) /\
 is_zero(Store.acc(ReferenceMemoryStoresAddress.ReferenceMemoryStoresAddress.vm_gate size)store)=true /\
 MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(virtual_address store).
Definition final_events choices initial whole:Prop:=forall final state,
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num whole initial=Some final ->
 LoCircuit.LoCircuit.state_at[::]final=Some state ->
 is_zero(Store.acc 8774%num(LoCircuit.LoCircuit.current_values state))=false ->
 is_zero(Store.acc 1297%num(LoCircuit.LoCircuit.current_values state))=true ->
 ordinary_event(LoCircuit.LoCircuit.current_values state).
End MemoryStoreAddressFourEventSupport.
