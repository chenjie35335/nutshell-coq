From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 CSRPortIFUCacheStateRegister CSRPortIFUCacheStateBits CSRPortIFUCacheStateCone CSRPortIFUCacheStep.
From NutFixed Require Import CheckerWiring CSRPortIFUTags CSRPortIFUTagStep CSRPortIFUCacheRequestOrigin CSRPortIFUCacheResponseState.
From NutFixed Require Import CSRPortIFUTagHistory.
From NutFixed Require Import CSRPortIFURenew CSRPortIFUValidCell CSRPortIFUControl CSRPortIFUClean CSRPortPCFIFO.
From NutFixed Require Import CSRPortIFURelayPath.
From NutFixed Require Import CSRPortIFUExchange CSRPortIFUValidBeat IBF91Cone CSRPortIFUReadyTypes ActualEdgeSnapshot CheckerSnapshot ForwardNodes.
Module CSRPortIFUPrecise.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCacheRequestOrigin.CSRPortIFUCacheRequestOrigin
 CSRPortIFURelayPath.CSRPortIFURelayPath CSRPortIFUControl.CSRPortIFUControl CSRPortPCFIFO.CSRPortPCFIFO.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Section Prefix.
Variables (choices:F.invalid_choices) (start:C.circuit_state).
Definition sent (xs:seq C.sample) (tag:bits) :=
 exists pref i rest before after (v:edge_view choices (F.Cycle (size pref)) before i after),
 xs=pref++i::rest /\ ProtocolRun.execute choices start pref before /\
 R.eval_module choices (F.Cycle (size pref)) 1 [::lo_module_0] 0%num [::] before i false=Some after /\
 clear (lane_store v)=false /\ issued (lane_store v)=true /\ tag=feed (lane_store v).
Lemma extend xs tag sample:sent xs tag ->sent (rcons xs sample) tag.
Proof.
 move=> [p [i [suffix [prev [after [v [Eq Facts]]]]]]].
 exists p,i,(rcons suffix sample),prev,after,v. split;last exact Facts.
 by rewrite Eq rcons_cat.
Qed.
Lemma protected {p prev i st}(v:edge_view choices p prev i st):
 lsb (Store.acc 5709%num (lane_store v))=true ->
 is_zero (Store.acc 5865%num (lane_store v))=true ->
 is_zero (Store.acc 5860%num (lane_store v))=true.
Proof.
 move=> Old Hold.
 have Idle:lsb (Store.acc 5858%num (lane_store v))=false.
 { case H:(lsb (Store.acc 5858%num (lane_store v)));last reflexivity.
   have Bad:=CSRPortIFUExchange.CSRPortIFUExchange.full v H Old. by rewrite Bad in Hold. }
 have snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have B:=IBF91Cone.band_value _ _ _ _ 5860%num 204%num 5858%num
    (CSRPortIFUReadyTypes.CSRPortIFUReadyTypes.widths snap 204%num 1 ltac:(vm_compute;reflexivity))
    (CSRPortIFUReadyTypes.CSRPortIFUReadyTypes.widths snap 5858%num 1 ltac:(vm_compute;reflexivity))
    (CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ CSRPortIFUValidBeat.CSRPortIFUValidBeat.m5860)).
 unfold lane_store in Idle.
 by rewrite /lane_store (proj2 B) Idle andbF.
Qed.
Theorem relay xs tag:path choices start xs tag ->sent xs tag.
Proof.
 move=> Trace. induction Trace as [p i s0 s1 v Tr Ev Warm Clean M Live Hit|p i s0 s1 v word P IH Tr Ev Warm Clean Old Keep Avoid].
 - exists p,i,[::],s0,s1,v. split;first by rewrite cats1.
   exact (conj Tr (conj Ev (conj Clean (conj Hit Logic.eq_refl)))).
 - rewrite /forward (protected v Old Keep). exact (extend _ _ _ IH).
Qed.
End Prefix.
Print Assumptions relay.
End CSRPortIFUPrecise.
