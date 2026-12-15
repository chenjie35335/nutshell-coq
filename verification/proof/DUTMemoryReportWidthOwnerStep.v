From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryReportWidthFormat ParameterizedRFTransitionCone.
Module DUTMemoryReportWidthOwnerStep.




Definition owner := option (nat * (bool * Store.t)).
Definition captured_width (write:bool) (source:Store.t) :=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 7)(Store.acc (if write then 1851%num else 1834%num) source).
Definition correspondence (value:bits) (entry:owner) :=
 forall id write source,entry=Some(id,(write,source)) -> value=captured_width write source.
Definition advance id (store:Store.t) (entry:owner) : owner :=
 if is_zero(Store.acc (2%num) store) then
 if is_zero(Store.acc (1835%num) store) then
 if is_zero(Store.acc (1852%num) store) then entry else Some(id,(true,store))
 else Some(id,(false,store)) else None.
Local Opaque firrtl.LoCircuit.LoCircuit.fit.
Theorem next_owner_width {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id entry :
 correspondence (Store.acc (5%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) entry ->
 correspondence (Store.acc (5%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))
 (advance id (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) entry).
Proof.
 move=> Old.
 have Width:=DUTMemoryReportWidthFormat.DUTMemoryReportWidthFormat.next_width view.
 cbn zeta in Width.
 unfold correspondence,advance. move=> target write source.
 case Normal:(is_zero(Store.acc (2%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))); last discriminate.
 case Read:(is_zero(Store.acc (1835%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - case Write:(is_zero(Store.acc (1852%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
   + move=> Same. have Previous:=Old target write source Same.
     rewrite Width Normal Read Write Previous.
     unfold captured_width. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
   + move=> Same. inversion Same; subst target write source.
     rewrite Width Normal Read Write. reflexivity.
 - move=> Same. inversion Same; subst target write source.
   rewrite Width Normal Read. reflexivity.
Qed.
Print Assumptions next_owner_width.
End DUTMemoryReportWidthOwnerStep.
