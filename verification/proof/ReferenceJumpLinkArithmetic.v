From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts DUTAdd64Cone.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceArchitecturalPCBindings ReferenceComparisonArithmetic ReferenceBitwiseImmediatePaths.
Module ReferenceJumpLinkArithmetic.




Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Inductive operation:=JAL|JALR.
Definition add_node op:VarOrder.T:=match op with JAL=>33126%num|JALR=>33009%num end.
Definition tail_node op:VarOrder.T:=match op with JAL=>33125%num|JALR=>33008%num end.
Definition result_node op:VarOrder.T:=match op with JAL=>33124%num|JALR=>33007%num end.
Definition add_position op:=match op with JAL=>(249,127)|JALR=>(250,117)end.
Definition tail_position op:=match op with JAL=>(250,0)|JALR=>(250,118)end.
Definition result_position op:=match op with JAL=>(250,1)|JALR=>(250,119)end.
Theorem actual_value op:
 Store.acc(result_node op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 have TW:TE.vtyp 9700%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.field_type. cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.typed_fields List.In];tauto. }
 have Alias:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14718%num(@Eref VarOrder.T 9700%num)ltac:(apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statement_pending;cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statements List.In];tauto).
 have[TP _]:=ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)14718%num 9700%num Alias TW.
 have AddEq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(add_position op)(add_node op)(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 14718%num)(@Econst VarOrder.T(Fuint 3)[::false;false;true]))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity).
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ AddEq Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite TP in TA,Add. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 have TailEq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(tail_position op)(tail_node op)(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T(add_node op)))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity).
 have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ TailEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,Tail. rewrite TA in TT,Tail.
 change(TE.vtyp(tail_node op)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in TT.
 have Size:size(Store.acc(add_node op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc(tail_node op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc(add_node op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc(add_node op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 have ResultEq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(result_position op)(result_node op)(@Eref VarOrder.T(tail_node op))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity).
 have[_ Result]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ResultEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Result. rewrite TT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Result.
 rewrite Result Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)).
 reflexivity.
Qed.
Theorem actual_number op:
 to_Zpos(Store.acc(result_node op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 ((to_Zpos(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))+4)mod 2^64)%Z.
Proof. rewrite(actual_value op). exact(dut_add64_modular_value _ _). Qed.
End Actual.
Print Assumptions actual_number.
End ReferenceJumpLinkArithmetic.
