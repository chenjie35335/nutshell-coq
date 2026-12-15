From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryOriginalPrefixStoreUnique.
From NutProof Require IMCExceptionFaultOwnerValid IMCExceptionEventDelay.

Module IMCExceptionEventHistory.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.
Import MemoryOriginalPrefixStoreUnique.MemoryOriginalPrefixStoreUnique.
Local Opaque TE.vtyp Store.acc.

(* This is stored in the induction hypothesis. There is no reference
   to future checker edges. A trap is allowed on either adjacent beat. *)
Definition synced (s:Store.t) : Prop :=
 is_zero (Store.acc 8902%num s)=true ->
 Store.acc 8462%num s=[::~~is_zero (Store.acc 9772%num s) && ~~is_zero (Store.acc 14810%num s)].
Definition prefix choices initial whole bound : Prop :=
 forall k s, Nat.le k bound -> reached choices initial whole k s -> synced s.

Theorem seed choices initial whole s :
 reached choices initial whole 0 s -> is_zero (Store.acc 8902%num s)=false ->
 prefix choices initial whole 0.
Proof.
 move=>Initial Hot k t Bound Other. have Zero:k=0 by lia.
 subst k. rewrite (reached_store _ _ _ _ _ _ Other Initial).
 move=>Clear. rewrite Hot in Clear. discriminate Clear.
Qed.

Theorem advance choices initial whole k s :
 prefix choices initial whole k -> reached choices initial whole k.+1 s -> synced s ->
 prefix choices initial whole k.+1.
Proof.
 move=>Prior Step Here n t Bound Other.
 case: (Nat.eq_dec n k.+1)=>[Same|Earlier].
 - subst n. rewrite (reached_store _ _ _ _ _ _ Other Step). exact Here.
 - exact(Prior n t ltac:(lia) Other).
Qed.

Section Edges.
Context {choices p q r older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p older i0 s0)
 (wb:edge_view choices q s0 i1 s1)
 (obs:edge_view choices r s1 i2 s2).
Local Notation d := (lane_store ex).
Local Notation s := (lane_store obs).

(* Local ordinary and fault transitions establish the same induction
   invariant. On a bubble, the raw reference exception bits are unused. *)
Theorem ordinary :
 (is_zero (Store.acc 1297%num (lane_store wb))=false \/
  ~~is_zero (Store.acc 41924%num (lane_store wb))=false) ->
 (is_zero (Store.acc 8902%num s)=true -> is_zero (Store.acc 9772%num s)=false ->
    is_zero (Store.acc 14810%num s)=true) ->
 synced s /\ Store.acc 8462%num s=[::false].
Proof.
 move=> WB Local.
 have Event:Store.acc 8462%num s=[::false].
 { rewrite (IMCExceptionEventDelay.IMCExceptionEventDelay.wb_to_checker ex wb obs).
   destruct WB as [Hot|Quiet];first by rewrite Hot.
   by rewrite Quiet andbF. }
 split;last exact Event. move=> Clear. rewrite Event.
 case Valid:(is_zero (Store.acc 9772%num s));first reflexivity.
 by rewrite (Local Clear Valid).
Qed.

Theorem active :
 Store.acc 8462%num s=[::true] ->
 is_zero (Store.acc 9772%num s)=false ->
 Store.acc 14810%num s=[::true] -> synced s.
Proof. move=> Event Valid Raised Clear. by rewrite Event Valid Raised. Qed.

(* Recover the reference alignment proof's local no-event premise
   for a completed, nontrapping memory owner. *)
Theorem quiet :
 synced s -> is_zero (Store.acc 42680%num d)=true ->
 is_zero (Store.acc 8902%num s)=true -> is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc 14810%num s)=true.
Proof.
 move=>Sync Quiet Clear Valid.
 have Eq:=Sync Clear.
 rewrite (IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.event_valid ex wb obs)
    Valid Quiet /= andbF in Eq.
 case Raised:(is_zero (Store.acc 14810%num s));first reflexivity.
 rewrite Raised in Eq. discriminate Eq.
Qed.
End Edges.
Print Assumptions seed.
Print Assumptions advance.
Print Assumptions ordinary.
Print Assumptions active.
Print Assumptions quiet.
End IMCExceptionEventHistory.
