From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseDestinationControl DUTDestinationControlBindings.
Module DUTBitwiseDestinationValues.
Theorem actual_write_enable {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 intros Ordinary Pattern.
 have Class:=DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.actual_class view f Ordinary Pattern.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 change(LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num(@Eprim_unop VarOrder.T(Uextr 2 2)(@Eref VarOrder.T 49965%num)))in N.
 destruct N as [_ [word [Eval Node]]].
 change(Some(extract 2 2(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some word)in Eval.
 have Equal:=Some_inj Eval. subst word.
 change(Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 2 2(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Node.
 rewrite Class in Node.
 destruct f;cbn[ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary]in Ordinary;try discriminate;
 destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))eqn:Fault;exact Node.
Qed.
Print Assumptions actual_write_enable.
End DUTBitwiseDestinationValues.
