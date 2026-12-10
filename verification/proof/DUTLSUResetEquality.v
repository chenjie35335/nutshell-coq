From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTLSUResetEqualityBindings ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTLSUResetEquality.
Ltac member:=apply DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.member_pending;cbn[DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.statements List.In];tauto.
Ltac typ:=apply DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.wire_type;cbn[DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.wires List.In];tauto.
Theorem same_reset {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have A:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44960%num 41574%num 1 ltac:(member)ltac:(typ).
 have B:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41574%num 8010%num 1 ltac:(member)ltac:(typ).
 have C:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8010%num 1297%num 1 ltac:(member)ltac:(typ).
 have D:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1 ltac:(member)ltac:(typ).
 rewrite A B C D. repeat rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions same_reset.
End DUTLSUResetEquality.
