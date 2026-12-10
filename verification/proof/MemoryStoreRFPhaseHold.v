From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceMemoryStoreNoWrite RFPhaseCorrespondence DUTRFSharedTransitionView DUTRFSharedRegisterView ReferenceRFSharedRegisterView ReferenceRFActiveEffect.
Module MemoryStoreRFPhaseHold.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=DUTRFSharedMetadata.DUTRFSharedMetadata.
Module R:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module A:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma controls p:List.In p D.lanes ->P.rf_reset p=8144%num /\ P.rf_write_enable p=8029%num.
Proof. unfold D.lanes. move=>Member. apply List.in_map_iff in Member as[[index width][Equal Member]]. subst p. by []. Qed.
(* A phase induction step, with its preceding relation as a logical IH.
   Reset branches remain local actual controls, not run assumptions. *)
Theorem store_phase_hold choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8144%num(L.lane_store before))=true ->
 Store.acc 8029%num(L.lane_store before)=[::false] ->
 is_zero(Store.acc 8902%num(L.lane_store after))=true ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(L.lane_store after)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state before) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state after).
Proof.
 move=>Reset NoWrite RefReset Pattern IH p d DM RM Index.
 have RMember:=A.lane_member d RM.
 have Prior:=IH p d DM RM Index.
 have Width:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_width _ choices p0 older i0 s0 before RMember.
 have DWidth:size(Store.acc(P.rf_register p)(L.lane_store before))=64.
 { change(size(Store.acc(P.rf_register p)(C.current_values(V.view_state before)))=64). by rewrite Prior. }
 have DNext:=DUTRFSharedTransitionView.DUTRFSharedTransitionView.lane_next_transition p choices p0 older i0 s0 before DM DWidth.
 have [ResetID WriteID]:=controls p DM.
 unfold DUTRFSharedTransitionView.DUTRFSharedTransitionView.transition_value in DNext.
 rewrite ResetID WriteID Reset NoWrite /= in DNext.
 have DCarry:=DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_two_views p choices p0 p1 older i0 s0 i1 s1 before after DM.
 have RCarry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views _ choices p0 p1 older i0 s0 i1 s1 before after RMember.
 have RNext:=A.actual_next d after RM.
 rewrite (ReferenceMemoryStoreNoWrite.ReferenceMemoryStoreNoWrite.store_transition after _ _ Pattern) RefReset in RNext.
 change(Store.acc(P.rf_register p)(L.lane_store after)=Store.acc(R.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(C.next_registers(V.view_state after))).
 rewrite DCarry DNext RNext RCarry.
 rewrite Prior. by rewrite -Width low_size.
Qed.
Print Assumptions store_phase_hold.
End MemoryStoreRFPhaseHold.
