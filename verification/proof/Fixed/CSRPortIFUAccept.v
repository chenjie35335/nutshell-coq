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
From NutFixed Require Import CSRPortIFUPrecise CSRPortIFUActiveCache CSRPortIFUTagRoute CSRPortIFURequest.
Module CSRPortIFUAccept.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCacheRequestOrigin.CSRPortIFUCacheRequestOrigin
 CSRPortIFURelayPath.CSRPortIFURelayPath CSRPortIFUControl.CSRPortIFUControl CSRPortPCFIFO.CSRPortPCFIFO
 CSRPortIFUPrecise.CSRPortIFUPrecise CSRPortIFUActiveCache.CSRPortIFUActiveCache.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem resolve choices init start xs tag:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 held choices start xs tag ->
 sent choices start xs tag.
Proof.
 move=> Init Tr.
 induction Tr as [pref i before after v Prefix Eval Warm Entry|pref i before after v tag Tr IH Prefix Eval Warm Busy Blocked].
 - have Clear:=CSRPortIFUClean.CSRPortIFUClean.accepted v Entry.
   have Fire:=CSRPortIFUTagStep.CSRPortIFUTagStep.fire v Entry.
   have [Ready Live]:=CSRPortIFURequest.CSRPortIFURequest.accepted v Fire.
   rewrite /payload (CSRPortIFUTagRoute.CSRPortIFUTagRoute.route v) fitted_twice.
   case Mode:(is_zero (Store.acc 5851%num (lane_store v)));rewrite Mode in Live.
   + have Buffer:=CSRPortIFURelayPath.CSRPortIFURelayPath.observed _ _ _ _ _ _ _ _ v Init Prefix Live.
     have Sent:=CSRPortIFUPrecise.CSRPortIFUPrecise.relay _ _ _ _ Buffer.
     rewrite (CSRPortIFURelayPath.CSRPortIFURelayPath.sized _ _ _ _ Buffer).
     exact (CSRPortIFUPrecise.CSRPortIFUPrecise.extend _ _ _ _ _ Sent).
   + exists pref,i,[::],before,after,v. split;first by rewrite cats1.
     split;first exact Prefix. split;first exact Eval. split;first exact Clear.
     split;last reflexivity. by rewrite /issued Mode Ready Live.
 - exact (CSRPortIFUPrecise.CSRPortIFUPrecise.extend _ _ _ _ _ IH).
Qed.
Theorem delivered choices init start xs phase previous sample states
 (v:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 5596%num (lane_store v)=[::true] ->
 sent choices start xs (Store.acc 5565%num (lane_store v)).
Proof.
 move=> Init Trace Live.
 exact (resolve _ _ _ _ _ Init (CSRPortIFUActiveCache.CSRPortIFUActiveCache.response _ _ _ _ _ _ _ _ v Init Trace Live)).
Qed.
Print Assumptions delivered.
End CSRPortIFUAccept.
