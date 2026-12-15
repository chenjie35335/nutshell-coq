From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CControlCaptureDecode JALCaptureFunctionModes JALRCaptureFunctionModes.
Module CControlCaptureModes.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem direct_modes:
 CControlCaptureDecode.CControlCaptureDecode.O.pattern CControlCaptureDecode.CControlCaptureDecode.O.CJ(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 exists f,LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7(JALActualResolvedTarget.JALActualResolvedTarget.code f).
Proof.
 move=>Pattern Input. have[Function[FU _]]:=CControlCaptureDecode.CControlCaptureDecode.base_fields view CControlCaptureDecode.CControlCaptureDecode.O.CJ Pattern.
 exact(JALCaptureFunctionModes.JALCaptureFunctionModes.normal_modes view (conj Function FU) Input).
Qed.
Theorem register_modes op:
 (op=CControlCaptureDecode.CControlCaptureDecode.O.CJR \/ op=CControlCaptureDecode.CControlCaptureDecode.O.CJALR) ->CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 exists f,LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7(JALRActualResolvedTarget.JALRActualResolvedTarget.code f).
Proof.
 move=>Cases Pattern Input. have[Function[FU _]]:=CControlCaptureDecode.CControlCaptureDecode.base_fields view op Pattern.
 have Function90:Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 90.
 { destruct Cases as[Case|Case];subst op;exact Function. }
 exact(JALRCaptureFunctionModes.JALRCaptureFunctionModes.normal_modes view (conj Function90 FU) Input).
Qed.
End Actual.
End CControlCaptureModes.
