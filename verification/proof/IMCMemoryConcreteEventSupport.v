From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require LoRunPrefixSamples CompressedMemoryFullBusCompatibility CompressedMemoryDecodeSelection CompressedMemoryRequestReportAddress ReferenceCompressedMemoryReportAddress ReferenceCompressedMemoryDataRead MemoryCanonicalAddress39 MemoryOrdinaryLoadAddressEventSupport MemoryStoreAddressFourEventSupport MemoryStoreAllNarrowCompatibleSupport.
Module IMCMemoryConcreteEventSupport.
(* These predicates concern only the final compared memory event.
   VM-off follows internally from the shared IMC software-CSR invariant. *)
Definition compressed_address_event write store:Prop:=exists op,
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=write /\ CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 14936%num store) /\
 MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(CompressedMemoryRequestReportAddress.CompressedMemoryRequestReportAddress.virtual_address op store).
Definition ordinary_load_address_event store:Prop:=exists fun3,
 fun3<7 /\ MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern fun3(Store.acc 14936%num store) /\
 MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryOrdinaryLoadAddressEventSupport.MemoryOrdinaryLoadAddressEventSupport.virtual_address store).
Definition ordinary_store_address_event store:Prop:=exists fun3,
 fun3<4 /\ MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern fun3(Store.acc 14936%num store) /\
 MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryStoreAddressFourEventSupport.MemoryStoreAddressFourEventSupport.virtual_address store).
Definition load_address_event store:Prop:=ordinary_load_address_event store \/compressed_address_event false store.
Definition store_address_event store:Prop:=ordinary_store_address_event store \/compressed_address_event true store.
(* SD and SDSP retain arbitrary source values. SW carries a full register
   on the reference bus and therefore requires repeated source halves;
   SWSP retains the old zero-low-word bus compatibility condition. *)
Definition compressed_payload_event store:Prop:=exists op,
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true /\ CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 14936%num store) /\
 (match op with
 | CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW=>extract 63 32(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedMemoryDataRead.ReferenceCompressedMemoryDataRead.data_read op)store))=
           extract 31 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedMemoryDataRead.ReferenceCompressedMemoryDataRead.data_read op)store))
 | CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSWSP=>extract 31 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedMemoryDataRead.ReferenceCompressedMemoryDataRead.data_read op)store))=zeros 32
 | _=>True end).
Definition store_payload_event store:Prop:=
 MemoryStoreAllNarrowCompatibleSupport.MemoryStoreAllNarrowCompatibleSupport.compatible_store store \/
 compressed_payload_event store.
(* The compatibility condition is required only when assertion 79 is
   actually enabled in the final observation of this execution. *)
Definition final_payload_events choices inputs initial:Prop:=forall final state,
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num
 (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)initial=Some final ->
 LoCircuit.LoCircuit.state_at[::]final=Some state ->
 LoFormalVerification.LoFormalVerification.expr_true choices
 (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)[::]
 (LoFormalExpr.LoFormalExpr.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts
 lo_assert_79_enable state ->store_payload_event(LoCircuit.LoCircuit.current_values state).
Lemma old_load_included store:
 MemoryOrdinaryLoadAddressEventSupport.MemoryOrdinaryLoadAddressEventSupport.ordinary_event store ->load_address_event store.
Proof. move=>[fun3[Bound[Pattern[VM Canonical]]]]. left. exists fun3. exact(conj Bound(conj Pattern Canonical)). Qed.
Lemma old_store_address_included store:
 MemoryStoreAddressFourEventSupport.MemoryStoreAddressFourEventSupport.ordinary_event store ->store_address_event store.
Proof. move=>[fun3[Bound[Pattern[VM Canonical]]]]. left. exists fun3. exact(conj Bound(conj Pattern Canonical)). Qed.
Lemma old_store_payload_included store:
 MemoryStoreAllNarrowCompatibleSupport.MemoryStoreAllNarrowCompatibleSupport.compatible_store store ->store_payload_event store.
Proof. move=>Old;left;exact Old. Qed.
End IMCMemoryConcreteEventSupport.
