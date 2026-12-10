From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSURequestPropertiesBindings DUTLSUMisalignmentBindings DUTLSExecMisaligned DUTLSURequestOwner DUTLSUInputBindings ActualRegisterLane ParameterizedRFTransitionCone EffectiveWriteIntent.
Module DUTLSURequestProperties.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem request_implies_aligned :is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Active. split.
 - have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44972%num 45248%num 1
 ltac:(apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto)
 ltac:(apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto).
   have Width:size(Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have[bit Word]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
   destruct bit;last exact Word.
   have Disabled:=DUTLSExecMisaligned.DUTLSExecMisaligned.misalignment_disables_request view(or_introl Word).
   rewrite Disabled in Active. discriminate Active.
 - have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44971%num 45247%num 1
 ltac:(apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto)
 ltac:(apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto).
   have Width:size(Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have[bit Word]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
   destruct bit;last exact Word.
   have Disabled:=DUTLSExecMisaligned.DUTLSExecMisaligned.misalignment_disables_request view(or_intror Word).
   rewrite Disabled in Active. discriminate Active.
Qed.
Theorem idle_request_input :Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Idle Active.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41573%num 41572%num 1
 ltac:(apply DUTLSUInputBindings.DUTLSUInputBindings.member_pending;cbn[DUTLSUInputBindings.DUTLSUInputBindings.statements List.In];tauto)
 ltac:(apply DUTLSUInputBindings.DUTLSUInputBindings.wire_type;cbn[DUTLSUInputBindings.DUTLSUInputBindings.wires List.In];tauto).
 have Width:size(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[bit Word]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 destruct bit;first exact Word.
 have Disabled:=DUTLSURequestOwner.DUTLSURequestOwner.idle_no_input_disables_request view Idle Word.
 rewrite Disabled in Active. discriminate Active.
Qed.
Theorem page_fault_zero :Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 45249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> PF.
 have Typ:TE.vtyp 44943%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSURequestPropertiesBindings.DUTLSURequestPropertiesBindings.wire_type. cbn[DUTLSURequestPropertiesBindings.DUTLSURequestPropertiesBindings.wires List.In];tauto. }
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44943%num 41561%num 1(DUTLSURequestPropertiesBindings.DUTLSURequestPropertiesBindings.statement_by_index 1 erefl)Typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45249%num(@Eref VarOrder.T 44943%num)(DUTLSURequestPropertiesBindings.DUTLSURequestPropertiesBindings.statement_by_index 0 erefl).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Typ Alias PF in Value. exact Value.
Qed.
End Actual.
Print Assumptions request_implies_aligned.
Print Assumptions idle_request_input.
Print Assumptions page_fault_zero.
End DUTLSURequestProperties.
