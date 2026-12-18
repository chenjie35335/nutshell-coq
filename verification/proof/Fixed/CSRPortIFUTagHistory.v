From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 CSRPortIFUCacheStateRegister CSRPortIFUCacheStateBits CSRPortIFUCacheStateCone CSRPortIFUCacheStep.
From NutFixed Require Import CheckerWiring CSRPortIFUTags CSRPortIFUTagStep CSRPortIFUCacheRequestOrigin CSRPortIFUCacheResponseState.
Module CSRPortIFUTagHistory.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCacheRequestOrigin.CSRPortIFUCacheRequestOrigin
 CSRPortIFUTags.CSRPortIFUTags CSRPortIFUTagStep.CSRPortIFUTagStep.
Definition from_edge b choices start xs tag:=
 exists prefix sample suffix before after
 (view:edge_view choices (F.Cycle (size prefix)) before sample after),
 xs=prefix ++ sample::suffix /\ ProtocolRun.execute choices start prefix before /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] before sample false=Some after /\
 is_zero (Store.acc (gate b) (lane_store view))=false /\ tag=C.fit (Fuint 87) (Store.acc (incoming b) (lane_store view)).
Lemma later b choices start xs sample tag:from_edge b choices start xs tag ->
 from_edge b choices start (rcons xs sample) (C.fit (Fuint 87) tag).
Proof.
 move=> [pref [i [suff [before [after [view [Eq [Prev [Ev [Gate Tag]]]]]]]]]].
 exists pref,i,(rcons suff sample),before,after,view.
 split;first by rewrite Eq rcons_cat.
 rewrite Tag fitted_twice. exact (conj Prev (conj Ev (conj Gate Logic.eq_refl))).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem history choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall final state, ProtocolRun.execute choices start xs final ->
 C.state_at [::] final = Some state ->
 is_zero (Store.acc 5591%num (C.next_registers state)) = false -> from_edge Cache choices start xs (Store.acc (reg Cache) (C.next_registers state)).
Proof.
 move=> Init. elim/last_ind: xs => [|xs sample IH] final state Trace Root Live.
 - have [old [At [_ Zero]]] := CSRPortIFUCacheStateRegister.CSRPortIFUCacheStateRegister.initialized choices init start Init.
   change (Some start = Some final) in Trace. injection Trace as Same. subst final.
   rewrite Root in At. injection At as Same. subst old.
   rewrite Zero in Live. discriminate.
 - have [before [Earlier Eval]] := ProtocolRun.split_last choices start xs sample final Trace.
   have [view _] := successful_edge_view _ _ _ _ _ Eval.
   have At := view_root view. rewrite Root in At. injection At as Same. subst state.
   rewrite (step view Cache).
   case Gate:(is_zero (Store.acc (gate Cache) (lane_store view)));last first.
   { exists xs,sample,[::],before,final,view. split;first by rewrite cats1.
     exact (conj Earlier (conj Eval (conj Gate Logic.eq_refl))). }
   have [accepted [mmio [memreq [memresp [mmioreq [mmiodone [released [a [b [c [Front Next]]]]]]]]]]] :=
   CSRPortIFUCacheStep.CSRPortIFUCacheStep.actual choices init start xs (F.Cycle (size xs)) before sample final view Init Earlier.
   rewrite Next in Live.
   case Reset:(is_zero (Store.acc 157%num (lane_store view))) in Live; last discriminate.
   have Cases := cause accepted mmio memreq memresp mmioreq mmiodone released a b c Live.
   destruct Cases as [Accepted|OldBusy].
   + have Source := field_value _ _ _ 5669%num (Fuint 1) [::accepted] Front
     ltac:(unfold K.frontier; right; left; reflexivity).
     rewrite Accepted in Source.
     have Contradiction:=fire view Source. by rewrite Gate in Contradiction.
   + have [old [oa [ob [oc [OldRoot _]]]]] := CSRPortIFUCacheStateBits.CSRPortIFUCacheStateBits.prefix
     choices init start xs Init before Earlier.
     have Current := field_value _ _ _ 5591%num (Fuint 3) [::a;b;c] Front
     ltac:(unfold K.frontier; by left).
     have Carry := CSRPortIFUCacheStateRegister.CSRPortIFUCacheStateRegister.current_carry view old OldRoot.
     have OldWord := Logic.eq_trans (Logic.eq_sym Carry) Current.
     have Nonzero := Logic.eq_trans (f_equal is_zero OldWord) OldBusy.
     rewrite (carry view Cache old OldRoot). exact (later Cache choices start xs sample _ (IH before old Earlier OldRoot Nonzero)).
Qed.
Theorem observed choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 5591%num (lane_store view)) = false -> from_edge Cache choices start xs (Store.acc (reg Cache) (lane_store view)).
Proof.
 move=> Init Trace Live.
 have [old [a [b [c [Root _]]]]] := CSRPortIFUCacheStateBits.CSRPortIFUCacheStateBits.prefix choices init start xs Init previous Trace.
 have Carry := CSRPortIFUCacheStateRegister.CSRPortIFUCacheStateRegister.current_carry view old Root.
 have Nonzero := Logic.eq_trans (Logic.eq_sym (f_equal is_zero Carry)) Live.
 rewrite (carry view Cache old Root). exact (history choices init start xs Init previous old Trace Root Nonzero).
Qed.
Theorem response choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 5596%num (lane_store view)=[::true] ->
 from_edge Cache choices start xs (Store.acc 5565%num (lane_store view)).
Proof.
 move=> Init Trace Live. have [State _]:=CSRPortIFUCacheResponseState.CSRPortIFUCacheResponseState.actual
 choices init start xs phase previous sample states view Init Trace Live.
 apply (observed choices init start xs phase previous sample states view Init Trace).
 by rewrite State.
Qed.
Print Assumptions response.
End CSRPortIFUTagHistory.
