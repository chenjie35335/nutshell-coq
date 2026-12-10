From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUDividerControlActual MDUDividerControlBindings ParameterizedRFTransitionCone LoExpressionFacts.
Module MDUDividerStateGuards.
Theorem comparison {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)s literal id:
 s<5 ->literal<5 ->Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 s ->
 List.In(@Snode VarOrder.T id(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44509%num)(@Econst VarOrder.T(Fuint 3)(from_nat 3 literal))))MDUDividerControlBindings.MDUDividerControlBindings.statements ->
 Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::s==literal].
Proof.
 move=>Bound Literal State Member.
 have TState:=ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view 44509%num(Fuint 3)MDUDividerControlActual.MDUDividerControlActual.state_initial MDUDividerControlActual.MDUDividerControlActual.state_frame.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ id _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view id _ (MDUDividerControlBindings.MDUDividerControlBindings.pending _ Member))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TState ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal State in Value.
 rewrite Value. destruct s as[|[|[|[|[|s]]]]];try discriminate Bound;
 destruct literal as[|[|[|[|[|literal]]]]];try discriminate Literal;reflexivity.
Qed.
Theorem actual_guards {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)s:
 s<5 ->Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 s ->
 Store.acc 44527%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::s==1] /\
 Store.acc 44532%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::s==2] /\
 Store.acc 44538%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::s==3] /\
 Store.acc 44541%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::s==4] /\
 Store.acc 44887%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::s==0].
Proof.
 move=>Bound State.
 have G1:=comparison view s 1 44527%num Bound Logic.eq_refl State ltac:(cbn[MDUDividerControlBindings.MDUDividerControlBindings.statements List.In];tauto).
 have G2:=comparison view s 2 44532%num Bound Logic.eq_refl State ltac:(cbn[MDUDividerControlBindings.MDUDividerControlBindings.statements List.In];tauto).
 have G3:=comparison view s 3 44538%num Bound Logic.eq_refl State ltac:(cbn[MDUDividerControlBindings.MDUDividerControlBindings.statements List.In];tauto).
 have G4:=comparison view s 4 44541%num Bound Logic.eq_refl State ltac:(cbn[MDUDividerControlBindings.MDUDividerControlBindings.statements List.In];tauto).
 have G0:=comparison view s 0 44887%num Bound Logic.eq_refl State ltac:(cbn[MDUDividerControlBindings.MDUDividerControlBindings.statements List.In];tauto).
 exact(conj G1(conj G2(conj G3(conj G4 G0)))).
Qed.
Print Assumptions comparison.
Print Assumptions actual_guards.
End MDUDividerStateGuards.
