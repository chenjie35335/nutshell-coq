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
Module CSRPortIFURelayPath.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCacheRequestOrigin.CSRPortIFUCacheRequestOrigin
 CSRPortIFUTags.CSRPortIFUTags CSRPortIFUTagStep.CSRPortIFUTagStep CSRPortIFUTagHistory.CSRPortIFUTagHistory.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Import CSRPortIFUControl.CSRPortIFUControl CSRPortPCFIFO.CSRPortPCFIFO.
Definition translated x:= is_zero (Store.acc 5851%num x)=true.
Definition enabled x:= is_zero (Store.acc 5860%num x)=false.
Definition feed x:= C.fit (Fuint 87) (Store.acc 192%num x).
Definition forward x old:=if is_zero (Store.acc 5860%num x) then old else feed x.
Section Trace.
Variables (choices:F.invalid_choices) (start:C.circuit_state).
Inductive path:seq C.sample ->bits->Prop :=
| called pref i before after
 (v:edge_view choices (F.Cycle (size pref)) before i after):
 ProtocolRun.execute choices start pref before ->
 R.eval_module choices (F.Cycle (size pref)) 1 [::lo_module_0] 0%num [::] before i false=Some after ->
 is_zero (Store.acc 205%num (lane_store v))=true ->clear (lane_store v)=false ->
 translated (lane_store v) ->enabled (lane_store v) -> issued (lane_store v)=true ->
 path (rcons pref i) (feed (lane_store v))
| kept pref i before after
 (v:edge_view choices (F.Cycle (size pref)) before i after) old:
 path pref old ->ProtocolRun.execute choices start pref before ->
 R.eval_module choices (F.Cycle (size pref)) 1 [::lo_module_0] 0%num [::] before i false=Some after ->
 is_zero (Store.acc 205%num (lane_store v))=true ->clear (lane_store v)=false ->
 lsb (Store.acc 5709%num (lane_store v))=true ->
 is_zero (Store.acc 5865%num (lane_store v))=true ->
 (enabled (lane_store v) -> ~translated (lane_store v)) ->
 path (rcons pref i) (forward (lane_store v) old).
Lemma sized xs tag:path xs tag ->C.fit (Fuint 87) tag=tag.
Proof.
 move=> P. induction P.
 - by rewrite /feed fitted_twice.
 - unfold forward. case:(is_zero _);first assumption. by rewrite /feed fitted_twice.
Qed.
End Trace.
Lemma pair_decision (a b:bool):(a=false /\ b=true) \/ ~(a=false /\ b=true).
Proof. by case:a;case:b;intuition discriminate. Qed.
Lemma reach choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall final,ProtocolRun.execute choices start xs final ->
 exists state,C.state_at [::] final=Some state /\
 (lsb (Store.acc 5709%num (C.next_registers state))=true ->
 path choices start xs (Store.acc (reg Relay) (C.next_registers state))).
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
   have [Reset [Clean Origin]]:=CSRPortIFURenew.CSRPortIFURenew.origin v Live.
   rewrite (proj1 (CSRPortIFUClean.CSRPortIFUClean.pulses v)) in Clean.
   have Fresh:clear (lane_store v)=false by move:Clean;case:(clear _).
   have Matched (Hit:enabled (lane_store v)) (Mode:translated (lane_store v)) :
     path choices start (rcons xs sample) (feed (lane_store v)).
   { exact (called choices start xs sample previous final v Prior Eval Reset Fresh Mode Hit
       (CSRPortIFUControl.CSRPortIFUControl.relay v Hit Mode)). }
   cbn [gate incoming].
   have New:(enabled (lane_store v) /\ translated (lane_store v)) \/ ~(enabled (lane_store v) /\ translated (lane_store v)).
   { exact (pair_decision _ _). }
   have [Both|NoneNew]:=New.
   { have [H M]:=Both. unfold enabled in H. rewrite H. exact (Matched H M). }
   have [[Hit Mode]|[Earlier Hold]]:=Origin.
   { exfalso. exact (NoneNew (conj Hit Mode)). }
   have [prior [Root Source]]:=IH previous Prior.
   have Keep:=CSRPortIFUValidCell.CSRPortIFUValidCell.carry v CSRPortIFUValidCell.CSRPortIFUValidCell.Live prior Root.
   cbn [CSRPortIFUValidCell.CSRPortIFUValidCell.reg] in Keep. have Before:=Earlier. rewrite Keep in Earlier.
   have Old:=Source Earlier.
   have Continue:=kept choices start xs sample previous final v _ Old Prior Eval Reset Fresh Before Hold
    (fun H M=>NoneNew (conj H M)).
   rewrite (carry v Relay prior Root). unfold forward in Continue.
   case Gate:(is_zero (Store.acc 5860%num (lane_store v)));rewrite Gate in Continue.
   + rewrite (sized _ _ _ _ Old). exact Continue.
   + exact Continue.
Qed.
Theorem observed choices init start xs phase previous sample states
 (v:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 lsb (Store.acc 5709%num (lane_store v))=true ->
 path choices start xs (Store.acc 5697%num (lane_store v)).
Proof.
 move=> Init Trace. have [st [Root Fact]]:=reach _ _ _ _ Init _ Trace.
 have Eq:=carry v Relay st Root. cbn [reg] in Eq.
 have Keep:=CSRPortIFUValidCell.CSRPortIFUValidCell.carry v CSRPortIFUValidCell.CSRPortIFUValidCell.Live st Root.
 cbn [CSRPortIFUValidCell.CSRPortIFUValidCell.reg] in Keep.
 rewrite Keep Eq. exact Fact.
Qed.
Print Assumptions observed.
End CSRPortIFURelayPath.
