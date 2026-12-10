From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require JumpRedirectTargetBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone FetchSequentialPCStep FetchSequentialPCBindings FetchPCResetStallStep ReferenceRFStandardSourceLeaves.
From NutProof Require MOURedirectTargetBindings.
Module MOURedirectTarget.
Module B:=MOURedirectTargetBindings.MOURedirectTargetBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac field:=apply B.field_type;cbn[B.fields List.In];tauto.
Theorem actual_plus4:
 Store.acc 41779%num(A.lane_store view)=low 39(LoFirrtl.addB_ext(low 39(Store.acc 8007%num(A.lane_store view)))(from_nat 3 4)).
Proof.
 have Source:=A.lane_reference_connection view 41409%num 8007%num 39 ltac:(member)ltac:(field).
 have Target:=A.lane_reference_connection view 41779%num 41830%num 39 ltac:(member)ltac:(field).
 have[TA Add]:=P.node_legacy choices phase[::]_ _ 41850%num _
 (V.view_nodes view 41850%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 41409%num)(@Econst VarOrder.T(Fuint 3)(from_nat 3 4)))ltac:(member))Logic.eq_refl.
 have PCType:=B.field_type view 41409%num(Fuint 39)ltac:(cbn[B.fields List.In];tauto).
 rewrite value_binary P.value_ref P.value_literal in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add. rewrite PCType in TA,Add.
 have[_ Tail]:=P.node_legacy choices phase[::]_ _ 41830%num _
 (V.view_nodes view 41830%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 41850%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 41850%num(A.lane_store view))=40 by rewrite Add P.fit_uint_low size_low.
 change(Store.acc 41830%num(A.lane_store view)=C.fit(Fuint 39)(low(size(Store.acc 41850%num(A.lane_store view))-1)(Store.acc 41850%num(A.lane_store view))))in Tail.
 by rewrite Target Tail Size Add Source !P.fit_uint_low !(low_low _(leqnn 39))(low_low _(erefl true:39<=40)).
Qed.
End Actual.
End MOURedirectTarget.
Print Assumptions MOURedirectTarget.actual_plus4.
