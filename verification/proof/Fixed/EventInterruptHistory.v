From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows TLBExecution RFPortObservation EventInterruptRegisters.
Module EventInterruptHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Definition emitted (x:Store.t) := C.fit (Fuint 4) (Store.acc 76621%num x).
Definition inflight (stores:seq Store.t) := if stores is x::_ then emitted x else zeros 4.
Definition waiting (stores:seq Store.t) := if stores is _::past then inflight past else zeros 4.
Definition delivered (stores:seq Store.t) := if stores is _::past then waiting past else zeros 4.
Lemma emitted_size x : size (emitted x) = 4.
Proof. by rewrite /emitted fit_uint_low size_low. Qed.
Lemma inflight_size stores : size (inflight stores) = 4.
Proof. destruct stores as [|x past];first exact (size_zeros 4). exact (emitted_size x). Qed.
Lemma waiting_size stores : size (waiting stores) = 4.
Proof. destruct stores as [|x past];first exact (size_zeros 4). exact (inflight_size past). Qed.
Lemma delivered_size stores : size (delivered stores) = 4.
Proof. destruct stores as [|x past];first exact (size_zeros 4). exact (waiting_size past). Qed.
Section Prefix.
Variables (choices:F.invalid_choices) (initSample:C.sample) (initial:C.circuit_state).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] initSample true = Some initial.
Lemma root_exists xs states stores : RFObservation.logged choices initial xs states stores ->
 exists state,C.state_at [::] states = Some state.
Proof.
 move=> Log. destruct Log as [|p prev earlier i final state Prior Eval Root].
 - have [a [A _]]:=EventInterruptRegisters.initialized EventInterruptRegisters.I0 _ _ _ Init.
   exact (ex_intro _ a A).
 exact (ex_intro _ state Root).
Qed.
Theorem history xs states stores : RFObservation.logged choices initial xs states stores ->
 forall state,C.state_at [::] states = Some state ->
 Store.acc 76619%num (C.next_registers state) = inflight stores /\
 Store.acc 76620%num (C.next_registers state) = waiting stores /\
 Store.acc 76620%num (C.current_values state) = delivered stores.
Proof.
 move=> Log. induction Log as [|prefix prev past i final state Prior IH Eval Root];move=> actual At.
 - have [a [A [_ Z]]]:=EventInterruptRegisters.initialized EventInterruptRegisters.I0 _ _ _ Init.
   have [b [B [Y X]]]:=EventInterruptRegisters.initialized EventInterruptRegisters.I1 _ _ _ Init.
   rewrite At in A,B. have Ea:=Some_inj A. have Eb:=Some_inj B. subst a. subst b.
   exact (conj Z (conj X Y)).
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in At,Root.
 have E:=Some_inj At. subst actual. have E':=Some_inj Root. subst state.
 have D:=EventInterruptRegisters.direct v EventInterruptRegisters.I0 Logic.eq_refl.
 have [old Old]:=root_exists _ _ _ Prior.
 have [A [B _]]:=IH old Old.
 have X:=Logic.eq_trans (EventInterruptRegisters.carry v EventInterruptRegisters.I0 old Old) A.
 have Y:=Logic.eq_trans (EventInterruptRegisters.carry v EventInterruptRegisters.I1 old Old) B.
 have U:=EventInterruptRegisters.direct v EventInterruptRegisters.I1 Logic.eq_refl.
 rewrite X (fit_at_width 4 (inflight past) (inflight_size past)) in U.
 exact (conj D (conj U Y)).
Qed.
Theorem observed xs states stores state : RFObservation.logged choices initial xs states stores ->
 C.state_at [::] states = Some state ->
 Store.acc 76620%num (C.current_values state) = delivered stores.
Proof. move=> Log Root. exact (proj2 (proj2 (history _ _ _ Log _ Root))). Qed.
End Prefix.
End EventInterruptHistory.
Print Assumptions EventInterruptHistory.history.
Print Assumptions EventInterruptHistory.observed.
