From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceCADDI4SPNImmediate ReferenceRFIndexedRead ReferenceImmediateMuxSemantics ReferenceBitwiseImmediateI.
Module ReferenceCADDI4SPNArithmetic.
Definition calculate left immediate:=low 64(LoFirrtl.addB_ext left immediate).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 26325%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 14779%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi4spn(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 14779%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity).
 have[RT Immediate]:=ReferenceCADDI4SPNImmediate.ReferenceCADDI4SPNImmediate.actual_typed_immediate view.
 have EA:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,35)26328%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite LT RT in TA,VA.
 change(TE.vtyp 26328%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65)in TA.
 change(Store.acc 26328%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(LoFirrtl.addB_ext(Store.acc 14779%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 26329%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in VA.
 have Width:size(Store.acc 26328%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 65 by rewrite VA ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have ET:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(311,36)26327%num _ Logic.eq_refl Logic.eq_refl.
 have[TT VT]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 change(Store.acc 26327%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 26328%num(ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 26328%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in VT.
 rewrite Width VA !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65))in VT.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(311,37)26325%num 26327%num 64 Logic.eq_refl Logic.eq_refl TT) VT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 64)) Immediate. reflexivity.
Qed.
End ReferenceCADDI4SPNArithmetic.
