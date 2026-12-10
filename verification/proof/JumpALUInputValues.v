From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require JumpALUInputTypes JumpALUInputBindings.
Module JumpALUInputValues.
Module B:=JumpALUInputBindings.JumpALUInputBindings.
Module T:=JumpALUInputTypes.JumpALUInputTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque NutCoreModel.lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac field:=apply T.field_type;cbn[T.typed_fields List.In];tauto.
Theorem actual_inputs {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 41615%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 7678%num(L.lane_store view)) /\
 Store.acc 41614%num(L.lane_store view)=C.fit(Fuint 39)(Store.acc 7676%num(L.lane_store view)).
Proof.
 have A:=L.lane_reference_connection view 41615%num 8008%num 64 ltac:(member)ltac:(field).
 have B0:=L.lane_reference_connection view 8008%num 7678%num 64 ltac:(member)ltac:(field).
 have C0:=L.lane_reference_connection view 41614%num 8007%num 39 ltac:(member)ltac:(field).
 have D0:=L.lane_reference_connection view 8007%num 7676%num 39 ltac:(member)ltac:(field).
 split;[by rewrite A B0 P.fit_idempotent|by rewrite C0 D0 P.fit_idempotent].
Qed.
End JumpALUInputValues.
