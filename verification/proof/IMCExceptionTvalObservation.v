From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCExceptionTrapRetiming IMCExceptionDelayedCSR IMCExceptionReferenceTVal.
Module IMCExceptionTvalObservation.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionEventComparison.IMCExceptionEventComparison.
Import IMCExceptionDelayedCSR.IMCExceptionDelayedCSR.
Local Opaque TE.vtyp.

Definition tval_pair {choices phase prev inputs states}
 (obs:edge_view choices phase prev inputs states) : Prop :=
 forall k,paired (Tval k) (lane_store obs) (LoCircuit.LoCircuit.next_registers (view_state obs)).

Theorem original_tval {choices phase prev inputs states}
 (obs:edge_view choices phase prev inputs states) :
 tval_pair obs ->
 is_zero (Store.acc 8902%num (lane_store obs))=true ->
 original STVal choices phase states /\ original MTVal choices phase states.
Proof.
 move=>Pair Reset.
 have S:=Pair DUTTValCSRBindings.DUTTValCSRBindings.STVal.
 have M:=Pair DUTTValCSRBindings.DUTTValCSRBindings.MTVal.
 have [RS RM]:=IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset_clear obs Reset.
 have [WS WM]:=IMCExceptionReferenceTVal.IMCExceptionReferenceTVal.ports obs.
 change (Store.acc 41872%num (lane_store obs)=low 64 (Store.acc 9653%num
    (LoCircuit.LoCircuit.next_registers (view_state obs)))) in S.
 change (Store.acc 41882%num (lane_store obs)=low 64 (Store.acc 9665%num
    (LoCircuit.LoCircuit.next_registers (view_state obs)))) in M.
 split.
 - apply (from_delayed obs STVal ltac:(left;reflexivity)).
   change (low 64 (Store.acc 41872%num (lane_store obs))=Store.acc 8960%num (lane_store obs)).
   by rewrite S RS WS !(low_low _ (leqnn 64)).
 - apply (from_delayed obs MTVal ltac:(right;left;reflexivity)).
   change (low 64 (Store.acc 41882%num (lane_store obs))=Store.acc 8981%num (lane_store obs)).
   by rewrite M RM WM !(low_low _ (leqnn 64)).
Qed.
Print Assumptions original_tval.
End IMCExceptionTvalObservation.
