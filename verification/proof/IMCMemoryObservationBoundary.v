From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCMemoryConcreteEventSupport LoRunPrefixSamples.
Module IMCMemoryObservationBoundary.
(* Keep the original comparison enables and complete predicates. Only the
   representation of an actually compared memory event is constrained. *)
Definition observation_condition choices inputs enable (condition:Store.t->Prop):Prop:=
 forall initial final state,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)initial=Some final ->
 LoCircuit.LoCircuit.state_at[::]final=Some state ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)[::]
  (LoFormalExpr.LoFormalExpr.PropertyEnable enable)lo_module_0_ports lo_module_0_stmts
  (match enable with 79=>lo_assert_79_enable|80=>lo_assert_80_enable|_=>lo_assert_82_enable end)state ->
 condition(LoCircuit.LoCircuit.current_values state).
Definition observation_conditions choices inputs:Prop:=
 observation_condition choices inputs 79 IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_payload_event /\
 observation_condition choices inputs 80 IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_address_event /\
 observation_condition choices inputs 82 IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.load_address_event.
End IMCMemoryObservationBoundary.
