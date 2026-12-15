From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require JumpALUInputTypes JumpALUInputBindings.
Module JumpALUInputValues.






Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac member:=apply NutProof.JumpALUInputBindings.JumpALUInputBindings.pending;cbn[NutProof.JumpALUInputBindings.JumpALUInputBindings.statements List.In];tauto.
Ltac field:=apply NutProof.JumpALUInputTypes.JumpALUInputTypes.field_type;cbn[NutProof.JumpALUInputTypes.JumpALUInputTypes.typed_fields List.In];tauto.
Theorem actual_inputs {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 7676%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have A:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41615%num 8008%num 64 ltac:(member)ltac:(field).
 have B0:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8008%num 7678%num 64 ltac:(member)ltac:(field).
 have C0:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41614%num 8007%num 39 ltac:(member)ltac:(field).
 have D0:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8007%num 7676%num 39 ltac:(member)ltac:(field).
 split;[by rewrite A B0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent|by rewrite C0 D0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent].
Qed.
End JumpALUInputValues.
