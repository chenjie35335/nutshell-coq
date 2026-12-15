From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTRFSharedMetadata ReferenceRFActiveEffectBindings.
From NutProof Require IMCExceptionReferenceBank.
From NutProof Require IMCExceptionWritebackRetire.
Module IMCExceptionReferenceBankCarry.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionFaultRowsAddress.IMCExceptionFaultRowsAddress.

(* Exact body of the frozen RFPhaseCorrespondence.state_relation. Keeping
   this definition transparent avoids requiring the full replay ledger. *)
Definition state_relation (state:LoCircuit.LoCircuit.module_state):Prop:=
 forall p d,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
 Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(LoCircuit.LoCircuit.current_values state)=
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.next_registers state).

(* The physical DUT bank and reference next bank may hold arbitrary
   nonzero data. Both arms of the reference valid mux preserve them. *)
Theorem carry {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (before:edge_view choices p1 s0 i1 s1)
 (after:edge_view choices p2 s1 i2 s2) i :
 state_relation (view_state before) ->
 is_zero (Store.acc 1297%num (lane_store before))=true ->
 is_zero (Store.acc 1297%num (lane_store after))=true ->
 Store.acc 8029%num (lane_store before)=[::false] ->
 is_zero (Store.acc (key i) (lane_store after))=false ->
 address_condition i (lane_store after) ->
 state_relation (view_state after).
Proof.
 move=>Previous Before After Disabled Active Failure p d DMember RMember Index.
 have Physical:=IMCExceptionWritebackRetire.IMCExceptionWritebackRetire.physical_hold
   ex before after Before Disabled p DMember.
 have Reference:=IMCExceptionReferenceBank.IMCExceptionReferenceBank.fault_next_two_views
   before after i d RMember After Active Failure.
 exact (Logic.eq_trans Physical
   (Logic.eq_trans (Previous p d DMember RMember Index) (Logic.eq_sym Reference))).
Qed.
Print Assumptions carry.
End IMCExceptionReferenceBankCarry.
