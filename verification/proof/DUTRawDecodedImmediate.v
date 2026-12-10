From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTImmediateOutputBindings DUTImmediateLookup.
Module DUTRawDecodedImmediate.
Definition decoded second store := LoCircuit.LoCircuit.fit (Fuint 64) (DUTImmediateLookup.DUTImmediateLookup.value_49900 second store).
Theorem actual_immediate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 Store.acc (if second then (2891%num) else (3333%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=decoded second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have E0:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 3 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields; cbn [iota]; right; right; right; left; reflexivity).
   have E1:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 4 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields; cbn [iota]; right; right; right; right; left; reflexivity).
   have E2:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 5 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields; cbn [iota]; right; right; right; right; right; left; reflexivity).
   cbn [DUTImmediateOutputBindings.DUTImmediateOutputBindings.capture DUTImmediateOutputBindings.DUTImmediateOutputBindings.source DUTImmediateOutputBindings.DUTImmediateOutputBindings.width nth] in E0,E1,E2.
   have Value:=proj2 (DUTImmediateLookup.DUTImmediateLookup.field_49900 view true).
   rewrite E0 E1 E2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Value. reflexivity.
 - have E0:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 0 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields; cbn [iota]; left; reflexivity).
   have E1:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 1 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields; cbn [iota]; right; left; reflexivity).
   have E2:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 2 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields; cbn [iota]; right; right; left; reflexivity).
   cbn [DUTImmediateOutputBindings.DUTImmediateOutputBindings.capture DUTImmediateOutputBindings.DUTImmediateOutputBindings.source DUTImmediateOutputBindings.DUTImmediateOutputBindings.width nth] in E0,E1,E2.
   have Value:=proj2 (DUTImmediateLookup.DUTImmediateLookup.field_49900 view false).
   rewrite E0 E1 E2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Value. reflexivity.
Qed.
Print Assumptions actual_immediate.
End DUTRawDecodedImmediate.
