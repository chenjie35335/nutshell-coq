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
From NutFixed Require Import CSRPortIFUValidBeat CSRPortIFUValidCell.
Module CSRPortIFUValidHistory.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCacheRequestOrigin.CSRPortIFUCacheRequestOrigin
 CSRPortIFUTags.CSRPortIFUTags CSRPortIFUTagStep.CSRPortIFUTagStep CSRPortIFUTagHistory.CSRPortIFUTagHistory.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Lemma issued choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall final,ProtocolRun.execute choices start xs final ->
 exists state,C.state_at [::] final=Some state /\
 (lsb (Store.acc 5709%num (C.next_registers state))=true ->
 from_edge Relay choices start xs (Store.acc (reg Relay) (C.next_registers state))).
Proof.
 move=> Init. elim/last_ind: xs => [|xs sample IH] final Trace.
 - have [st [Root Zero]]:=CSRPortIFUValidCell.CSRPortIFUValidCell.initial _ _ _
    CSRPortIFUValidCell.CSRPortIFUValidCell.Live Init.
   change (Some start=Some final) in Trace. injection Trace as Same. subst final.
   exists st. split;first exact Root.
   cbn [CSRPortIFUValidCell.CSRPortIFUValidCell.reg] in Zero. by rewrite Zero.
 - have [previous [Prior Eval]]:=ProtocolRun.split_last choices start xs sample final Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   exists (view_state v). split;first exact (view_root v).
   move=> Live. rewrite (CSRPortIFUTagStep.CSRPortIFUTagStep.step v Relay).
   case Gate:(is_zero (Store.acc (gate Relay) (lane_store v)));last first.
   { exists xs,sample,[::],previous,final,v. split;first by rewrite cats1.
     exact (conj Prior (conj Eval (conj Gate Logic.eq_refl))). }
   have [Bad|Earlier]:=CSRPortIFUValidBeat.CSRPortIFUValidBeat.origin v Live.
   { cbn [gate] in Gate. by rewrite Gate in Bad. }
   have [prior [Root Source]]:=IH previous Prior.
   have Keep:=CSRPortIFUValidCell.CSRPortIFUValidCell.carry v CSRPortIFUValidCell.CSRPortIFUValidCell.Live prior Root.
   cbn [CSRPortIFUValidCell.CSRPortIFUValidCell.reg] in Keep. rewrite Keep in Earlier.
   rewrite (carry v Relay prior Root). exact (later Relay choices start xs sample _ (Source Earlier)).
Qed.
Theorem observed choices init start xs phase previous sample states
 (v:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 lsb (Store.acc 5709%num (lane_store v))=true ->
 from_edge Relay choices start xs (Store.acc 5697%num (lane_store v)).
Proof.
 move=> Init Trace. have [st [Root Fact]]:=issued _ _ _ _ Init _ Trace.
 have Eq:=carry v Relay st Root. cbn [reg] in Eq.
 have Keep:=CSRPortIFUValidCell.CSRPortIFUValidCell.carry v CSRPortIFUValidCell.CSRPortIFUValidCell.Live st Root.
 cbn [CSRPortIFUValidCell.CSRPortIFUValidCell.reg] in Keep.
 rewrite Keep Eq. exact Fact.
Qed.
Print Assumptions observed.
End CSRPortIFUValidHistory.
