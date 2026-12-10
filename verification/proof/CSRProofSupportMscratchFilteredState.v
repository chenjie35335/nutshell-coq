From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Module CSRProofSupportMscratchFilteredState.
Definition expected (previous_store:option Store.t) (current_store:Store.t) : bits :=
 if is_zero(Store.acc 8902%num current_store) then
 match previous_store with None=>zeros 64|Some previous=>
 if is_zero(Store.acc 8902%num previous) then Store.acc 41899%num previous else zeros 64 end
 else zeros 64.
Definition invariant (states:LoCircuit.LoCircuit.circuit_state) previous_store current_store : Prop :=
 exists state, LoCircuit.LoCircuit.state_at [::] states=Some state /\
 current_store=LoCircuit.LoCircuit.current_values state /\
 Store.acc 9683%num (LoCircuit.LoCircuit.next_registers state)=expected previous_store current_store.
End CSRProofSupportMscratchFilteredState.
