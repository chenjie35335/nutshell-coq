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
Module CSRPortIFUTagRelay.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCacheRequestOrigin.CSRPortIFUCacheRequestOrigin
 CSRPortIFUTags.CSRPortIFUTags CSRPortIFUTagStep.CSRPortIFUTagStep CSRPortIFUTagHistory.CSRPortIFUTagHistory.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Lemma before_first choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall final,ProtocolRun.execute choices start xs final ->
 exists state,C.state_at [::] final=Some state /\
 (Store.acc (reg Relay) (C.next_registers state)=zeros 87 \/
 from_edge Relay choices start xs (Store.acc (reg Relay) (C.next_registers state))).
Proof.
 move=> Init. elim/last_ind: xs => [|xs sample IH] final Trace.
 - have [st [Root Zero]]:=initial _ _ _ Relay Init.
   change (Some start=Some final) in Trace. injection Trace as Same. subst final.
   exists st. exact (conj Root (or_introl Zero)).
 - have [previous [Prior Eval]]:=ProtocolRun.split_last choices start xs sample final Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   exists (view_state v). split;first exact (view_root v).
   rewrite (CSRPortIFUTagStep.CSRPortIFUTagStep.step v Relay).
   case Gate:(is_zero (Store.acc (gate Relay) (lane_store v)));last first.
   { right. exists xs,sample,[::],previous,final,v. split;first by rewrite cats1.
     exact (conj Prior (conj Eval (conj Gate Logic.eq_refl))). }
   have [prior [Root [Zero|Old]]]:=IH previous Prior.
   + left. rewrite (carry v Relay prior Root) Zero. by vm_compute.
   + right. rewrite (carry v Relay prior Root). exact (later Relay choices start xs sample _ Old).
Qed.
Theorem observed choices init start xs phase previous sample states
 (v:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 5697%num (lane_store v)=zeros 87 \/
 from_edge Relay choices start xs (Store.acc 5697%num (lane_store v)).
Proof.
 move=> Init Trace. have [st [Root Fact]]:=before_first _ _ _ _ Init _ Trace.
 have Eq:=carry v Relay st Root. cbn [reg] in Eq.
 rewrite Eq. exact Fact.
Qed.
Print Assumptions observed.
End CSRPortIFUTagRelay.
