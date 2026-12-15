From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MDUDividerDatapathBindings DUTRawRegisterIndexSemantics ParameterizedRFTransitionCone ReferenceRFStandardSourceLeaves.
Module MDUDividerDatapathActual.




Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.pending;cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equation sink body:
 List.In(@Snode VarOrder.T sink body)NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink body.
Proof. move=>Member. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.pending _ Member)). Qed.
Lemma extract_value sink source hi lo:
 List.In(@Snode VarOrder.T sink(@Eprim_unop VarOrder.T(Uextr hi lo)(@Eref VarOrder.T source)))NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract hi lo(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member.
 have Value:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink source hi lo(equation sink _ Member).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(size_extract hi lo(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))low_size in Value. exact Value.
Qed.
Theorem shift_parts:
 Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 128 64(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 63 0(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. split;apply extract_value;cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto. Qed.
Theorem remainder_slice:
 Store.acc 44515%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 128 65(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have Value:=extract_value 44515%num 44521%num 64 1 ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto).
 rewrite Value(proj1 shift_parts).
 have Keep:low 65(extract 128 64(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=extract 128 64(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { have Width:size(extract 128 64(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=65 by exact(size_extract _ _ _).
   rewrite -{1}Width low_size. reflexivity. }
 change(high 64(low 65(extract 128 64(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=high 64(low 129(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
 rewrite Keep /extract (high_high _ (Logic.eq_refl true:64<=65)). reflexivity.
Qed.
End Actual.
Print Assumptions shift_parts.
Print Assumptions remainder_slice.
End MDUDividerDatapathActual.
