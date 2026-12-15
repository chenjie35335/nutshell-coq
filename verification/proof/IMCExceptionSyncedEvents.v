From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceEventLocalEffects.
From NutProof Require IMCExceptionEventCases IMCExceptionEventHistory.
Module IMCExceptionSyncedEvents.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionEventComparison.IMCExceptionEventComparison.
Import IMCExceptionEventCases.IMCExceptionEventCases.
Import IMCExceptionEventHistory.IMCExceptionEventHistory.
Local Opaque TE.vtyp Store.acc lo_module_0_stmts lo_module_0_ports.

Section Actual.
Context {choices phase previous inputs states} (view:edge_view choices phase previous inputs states).
Local Notation s:=(lane_store view).
Hypothesis Events:synced s.

Theorem valid :
 lo_assert_backend_wbu_checker_assert_87_10 choices phase states.
Proof.
 apply(original_from_enabled view Valid). move=>Gate.
 have Reset:=enabled_reference_reset_clear view Valid10 Gate.
 change(Store.acc 8462%num s=Store.acc 8918%num s).
 by rewrite (Events Reset) (ReferenceEventLocalEffects.ReferenceEventLocalEffects.actual_valid view).
Qed.

(* A payload comparison needs only its own active case. Other event
   payloads may still have separate unresolved proof obligations. *)
Theorem payload k :
 (is_zero(Store.acc 8902%num s)=true -> Store.acc 8462%num s=[::true] ->
  is_zero(Store.acc 9772%num s)=false -> is_zero(Store.acc 14810%num s)=false ->
  Store.acc (dut (mapped k)) s=Store.acc (reference (mapped k)) s) ->
 original (mapped k) choices phase states.
Proof.
 move=>Active. apply(original_from_enabled view (mapped k)). move=>Gate.
 have Enabled:LoFormalVerification.LoFormalVerification.expr_true choices phase [::]
    (LoFormalExpr.LoFormalExpr.PropertyEnable (number k)) lo_module_0_ports lo_module_0_stmts
    (enable k) (view_state view) by destruct k;exact Gate.
 have Reset:=enabled_reference_reset_clear view k Enabled.
 have DUT:=Events Reset.
 have Ref:=ReferenceEventLocalEffects.ReferenceEventLocalEffects.actual_valid view.
 unfold ReferenceEventLocalEffects.ReferenceEventLocalEffects.active in Ref.
 case V:(is_zero(Store.acc 9772%num s)) in DUT,Ref;
 case E:(is_zero(Store.acc 14810%num s)) in DUT,Ref.
 - exfalso. exact(disabled choices phase (view_state view) k (or_introl (no_or view DUT Ref)) Enabled).
 - exfalso. exact(disabled choices phase (view_state view) k (or_introl (no_or view DUT Ref)) Enabled).
 - exfalso. exact(disabled choices phase (view_state view) k (or_introl (no_or view DUT Ref)) Enabled).
 - exact(Active Reset DUT V E).
Qed.
End Actual.
End IMCExceptionSyncedEvents.
