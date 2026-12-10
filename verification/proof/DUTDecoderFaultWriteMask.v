From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTClassBitPatternTags DUTDestinationControlBindings DUTBitwiseDestinationPorts ImmediatePayloadNodeSemantics.
Module DUTDecoderFaultWriteMask.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem fault_masks_write {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 is_zero(Store.acc(DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id second)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc (if second then 48519%num else 49905%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intro Fault.
 have Class:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view second.
 unfold DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Class. rewrite Fault in Class.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view second.
 destruct second.
 - have Eq:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
   change(LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)48519%num(@Eprim_unop VarOrder.T(Uextr 2 2)(@Eref VarOrder.T 48580%num)))in Eq.
   have [_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 48519%num 48580%num 2 2 Eq.
   cbn[DUTClassBitPatternTags.DUTClassBitPatternTags.class_id]in Class. rewrite Value Class. reflexivity.
 - have Eq:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
   change(LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num(@Eprim_unop VarOrder.T(Uextr 2 2)(@Eref VarOrder.T 49965%num)))in Eq.
   have [_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 49905%num 49965%num 2 2 Eq.
   cbn[DUTClassBitPatternTags.DUTClassBitPatternTags.class_id]in Class. rewrite Value Class. reflexivity.
Qed.
Theorem fault_masks_first_capture {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intro Fault. rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))(fault_masks_write view false Fault). reflexivity.
Qed.
Print Assumptions fault_masks_write.
Print Assumptions fault_masks_first_capture.
End DUTDecoderFaultWriteMask.
