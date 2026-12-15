From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionRunBoundary MemoryZeroStoreInstruction MemoryCanonicalAddress39 MemoryStoreAddressFourEventSupport MemoryOrdinaryLoadAddressEventSupport.
Module IMNoExceptionMemoryObservationBoundary.






(* The formatter mismatch concerns only low source bits of a narrow store.
   This predicate does not demand that the event be a store, does not forbid
   any IM opcode and leaves all SD data and narrow upper source bits free. *)
Definition payload_compatible(store:Store.t):Prop:=
 (NutProof.MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 0(Store.acc 14936%num store) ->extract 7 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num store))=zeros 8) /\
 (NutProof.MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 1(Store.acc 14936%num store) ->extract 15 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num store))=zeros 16) /\
 (NutProof.MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 2(Store.acc 14936%num store) ->extract 31 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num store))=zeros 32).
Definition observation_condition choices inputs enable (condition:Store.t->Prop):Prop:=
 forall initial final state,
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)initial=Some final ->
 firrtl.LoCircuit.LoCircuit.state_at[::]final=Some state ->
 LoFormalVerification.LoFormalVerification.expr_true choices(firrtl.LoFormalCircuit.LoFormalCircuit.observation_phase inputs)[::]
  (firrtl.LoFormalExpr.LoFormalExpr.PropertyEnable enable)lo_module_0_ports lo_module_0_stmts
  (match enable with 79=>lo_assert_79_enable|80=>lo_assert_80_enable|_=>lo_assert_82_enable end)state ->
 condition(firrtl.LoCircuit.LoCircuit.current_values state).
(* These are additional observation-boundary components, not complete
   final memory support theorems. The current shared RF induction also
   needs its explicit signed-DIV exceptional-pair admissibility boundary;
   signed39 address range alone does not repair an incorrect rs1 value. *)
Definition data_observation_boundary choices inputs:Prop:=NutProof.IMNoExceptionRunBoundary.IMNoExceptionRunBoundary.supported_run choices inputs /\
 observation_condition choices inputs 79 payload_compatible.
(* Memory's own actual address map is sign-extension from bit38, not a
   global restriction on registers or unrelated earlier memory events. *)
Definition store_address_observation_boundary choices inputs:Prop:=NutProof.IMNoExceptionRunBoundary.IMNoExceptionRunBoundary.supported_run choices inputs /\
 observation_condition choices inputs 80(fun store=>MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical
  (MemoryStoreAddressFourEventSupport.MemoryStoreAddressFourEventSupport.virtual_address store)).
Definition load_address_observation_boundary choices inputs:Prop:=NutProof.IMNoExceptionRunBoundary.IMNoExceptionRunBoundary.supported_run choices inputs /\
 observation_condition choices inputs 82(fun store=>MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical
  (MemoryOrdinaryLoadAddressEventSupport.MemoryOrdinaryLoadAddressEventSupport.virtual_address store)).
Lemma payload_at_size store n:n<4 ->NutProof.MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern n(Store.acc 14936%num store) ->payload_compatible store ->
 match n with
 |0=>extract 7 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num store))=zeros 8
 |1=>extract 15 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num store))=zeros 16
 |2=>extract 31 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num store))=zeros 32
 |_=>True end.
Proof.
 move=>Bound Pattern[Byte[Half Word]].
 destruct n as[|[|[|[|n]]]];try discriminate Bound;try exact I.
 - exact(Byte Pattern).
 - exact(Half Pattern).
 - exact(Word Pattern).
Qed.
End IMNoExceptionMemoryObservationBoundary.
Print Assumptions IMNoExceptionMemoryObservationBoundary.payload_at_size.
