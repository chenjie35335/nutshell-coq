From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel RFPendingEffectSemantics DUTRFSharedTransitionView DUTRFSharedRegisterView DUTRFSharedMetadata EffectiveWriteIntent EXWBCheckerTokenStep.
Module RFPendingEffect.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes.
Definition next_value p store :=
 if is_zero (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p) store) then
   if is_zero (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable p) store) then firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) store)
   else if Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p) store == from_nat 5 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)
        then firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data p) store)
        else firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) store)
 else from_nat 64 0.
Theorem actual_next p {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=next_value p (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Member.
 have [word [Driver Next]]:=DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_next_driver p choices phase previous inputs states view Member.
 have [DestType DestWidth]:=NutProof.DUTRFSharedTransitionView.DUTRFSharedTransitionView.lane_destination_type_width p choices phase previous inputs states view Member.
 have [LiteralWidth [Bound Encoding]]:=NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lane_encoding p Member.
 rewrite Next. unfold next_value.
 exact (RFPendingEffectSemantics.RFPendingEffectSemantics.register_transition_fitted p choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) word
 (NutProof.DUTRFSharedTransitionView.DUTRFSharedTransitionView.lane_cone_equations p choices phase previous inputs states view Member)
 (NutProof.DUTRFSharedTransitionView.DUTRFSharedTransitionView.lane_register_type p choices phase previous inputs states view Member)
 DestType DestWidth LiteralWidth Bound Encoding Driver).
Qed.
Record effect := Effect {
 effect_cycle : nat;
 effect_state : Store.t;
 effect_next_registers : Store.t;
 effect_wb_token : option nat;
 effect_wb_instruction : bits
}.
Definition actual_effect {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) cycle tokens :=
 Effect cycle (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))
 (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens) (Store.acc (7920%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Definition writes e := ~~is_zero (Store.acc (8029%num) (effect_state e)).
Definition physical_contract e := forall p, List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (effect_next_registers e)=next_value p (effect_state e).
Theorem actual_effect_contract {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) cycle tokens :
 physical_contract (actual_effect view cycle tokens).
Proof. move=> p Member. exact (actual_next p view Member). Qed.
Theorem actual_write_has_owner {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) cycle tokens :
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) tokens ->
 writes (actual_effect view cycle tokens)=true ->
 exists id, NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some id.
Proof.
 move=> [_ [WB _]] Write.
 change (~~is_zero (Store.acc (8029%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true) in Write.
 have Qualified:=EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write view.
 have WriteTrue:Store.acc (8029%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite Qualified in Write *.
   destruct ((~~is_zero (Store.acc (7875%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) &&
     (~~is_zero (Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))); [reflexivity|discriminate Write]. }
 have [_ Valid]:=proj1 (EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write_iff view) WriteTrue.
 unfold NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in WB. rewrite Valid in WB. cbn in WB.
 destruct (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens) as [id|] eqn:Owner.
 - exists id. reflexivity.
 - discriminate WB.
Qed.
Print Assumptions actual_next.
Print Assumptions actual_effect_contract.
Print Assumptions actual_write_has_owner.
End RFPendingEffect.
