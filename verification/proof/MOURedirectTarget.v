From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require JumpRedirectTargetBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone FetchSequentialPCStep FetchSequentialPCBindings FetchPCResetStallStep ReferenceRFStandardSourceLeaves.
From NutProof Require MOURedirectTargetBindings.
Module MOURedirectTarget.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac member:=apply NutProof.MOURedirectTargetBindings.MOURedirectTargetBindings.pending;cbn[NutProof.MOURedirectTargetBindings.MOURedirectTargetBindings.statements List.In];tauto.
Ltac field:=apply NutProof.MOURedirectTargetBindings.MOURedirectTargetBindings.field_type;cbn[NutProof.MOURedirectTargetBindings.MOURedirectTargetBindings.fields List.In];tauto.
Theorem actual_plus4:
 Store.acc 41779%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(low 39(Store.acc 8007%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 3 4)).
Proof.
 have Source:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41409%num 8007%num 39 ltac:(member)ltac:(field).
 have Target:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41779%num 41830%num 39 ltac:(member)ltac:(field).
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 41850%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41850%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 41409%num)(@Econst VarOrder.T(Fuint 3)(from_nat 3 4)))ltac:(member))Logic.eq_refl.
 have PCType:=NutProof.MOURedirectTargetBindings.MOURedirectTargetBindings.field_type view 41409%num(Fuint 39)ltac:(cbn[NutProof.MOURedirectTargetBindings.MOURedirectTargetBindings.fields List.In];tauto).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add. rewrite PCType in TA,Add.
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 41830%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41830%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 41850%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 41850%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=40 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 41830%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(low(size(Store.acc 41850%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 41850%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 by rewrite Target Tail Size Add Source !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _(leqnn 39))(low_low _(erefl true:39<=40)).
Qed.
End Actual.
End MOURedirectTarget.
Print Assumptions MOURedirectTarget.actual_plus4.
