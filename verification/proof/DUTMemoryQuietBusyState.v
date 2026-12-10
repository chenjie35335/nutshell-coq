From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLSUInnerStateCases DUTLSUInnerStateTransition DUTLSExecPartialResponse DUTLSUResponseRoute BooleanNodeZero.
Module DUTMemoryQuietBusyState.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem mode1_next_cases:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0 \/
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 1 \/
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 2.
Proof.
 move=> Word. have Width:size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite Word size_from_nat.
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 have Cases:=DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_1 view Word.
 rewrite Cases in Next.
 case Reset:(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
 - case First:(is_zero(Store.acc 45508%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
   + case Cancel:(is_zero(Store.acc 45510%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
     * right;left;exact Next.
     * left;exact Next.
   + right;right;exact Next.
 - left;exact Next.
Qed.
Theorem mode2_no_backend_next:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 2 else from_nat 2 0.
Proof.
 move=> Word Backend.
 have Response:Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view).
 have TR:TE.vtyp 44975%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wire_type;cbn[DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wires List.In];tauto. }
 have TV:TE.vtyp 44946%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wire_type;cbn[DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wires List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45506%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44975%num)(@Eref VarOrder.T 44946%num))(DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.statement_by_index 0(erefl true)).
 have FireZero:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45506%num 44975%num 44946%num TR TV(or_intror Response)Node.
 have Width:size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite Word size_from_nat.
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 have Cases:=DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_2 view Word.
 rewrite Cases FireZero in Next. exact Next.
Qed.
End Actual.
Print Assumptions mode1_next_cases.
Print Assumptions mode2_no_backend_next.
End DUTMemoryQuietBusyState.
