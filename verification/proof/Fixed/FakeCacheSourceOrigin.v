From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 FakeCacheStateRegister FakeCacheStateBits FakeCacheStateCone FakeCacheStep
 XbarAcceptedSource XbarSourceRegister FakeCacheSourceHold.
Module FakeCacheSourceOrigin.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module K := FakeCacheStateCone.FakeCacheStateCone.
Import ActualFlatEdgeView ActualRegisterLane.
Definition captured choices start xs word :=
 exists prefix sample suffix before after
 (view:edge_view choices (F.Cycle (size prefix)) before sample after),
 xs = prefix ++ sample :: suffix /\ ProtocolRun.execute choices start prefix before /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::]
 before sample false = Some after /\
 is_zero (Store.acc 59%num (lane_store view)) = true /\
 Store.acc 3515%num (lane_store view) = [::true] /\
 C.fit (Fuint 2) (Store.acc 7258%num (lane_store view)) = word.
Lemma extend choices start xs sample word : captured choices start xs word -> captured choices start (rcons xs sample) word.
Proof.
 move=> [prefix [input [suffix [before [after [view [Eq Rest]]]]]]].
 exists prefix,input,(rcons suffix sample),before,after,view.
 split; last exact Rest. by rewrite Eq rcons_cat.
Qed.
Lemma field_value te store front id typ word :
 V.frontier_facts te store front -> List.In (id,(typ,word)) front -> Store.acc id store = word.
Proof.
 move=> Facts Member. unfold V.frontier_facts in Facts.
 exact (proj2 ((proj1 (List.Forall_forall _ _) Facts) _ Member)).
Qed.
Lemma cause accepted mmio memreq memresp mmioreq mmiodone released a b c :
 is_zero (C.fit (Fuint 3) (from_nat 3 (K.next accepted mmio memreq memresp mmioreq mmiodone released a b c))) = false ->
 accepted = true \/ is_zero [::a;b;c] = false.
Proof.
 destruct a,b,c; intros Busy; try (right; reflexivity).
 destruct accepted; first (left; reflexivity).
 vm_compute in Busy. discriminate.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem history choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall final state, ProtocolRun.execute choices start xs final ->
 C.state_at [::] final = Some state ->
 is_zero (Store.acc 3436%num (C.next_registers state)) = false -> captured choices start xs (Store.acc 7196%num (C.next_registers state)).
Proof.
 move=> Init. elim/last_ind: xs => [|xs sample IH] final state Trace Root Live.
 - have [old [At [_ Zero]]] := FakeCacheStateRegister.FakeCacheStateRegister.initialized choices init start Init.
   change (Some start = Some final) in Trace. injection Trace as Same. subst final.
   rewrite Root in At. injection At as Same. subst old.
   rewrite Zero in Live. discriminate.
 - have [before [Earlier Eval]] := ProtocolRun.split_last choices start xs sample final Trace.
   have [view _] := successful_edge_view _ _ _ _ _ Eval.
   have At := view_root view. rewrite Root in At. injection At as Same. subst state.
   have [accepted [mmio [memreq [memresp [mmioreq [mmiodone [released [a [b [c [Front Next]]]]]]]]]]] :=
   FakeCacheStep.FakeCacheStep.actual choices init start xs (F.Cycle (size xs)) before sample final view Init Earlier.
   rewrite Next in Live.
   case Reset:(is_zero (Store.acc 59%num (lane_store view))) in Live; last discriminate.
   have Cases := cause accepted mmio memreq memresp mmioreq mmiodone released a b c Live.
   destruct Cases as [Accepted|OldBusy].
   + have Source := field_value _ _ _ 3515%num (Fuint 1) [::accepted] Front
     ltac:(unfold K.frontier; right; left; reflexivity).
     rewrite Accepted in Source.
     exists xs,sample,[::],before,final,view. split; first by rewrite cats1.
     have Captured := XbarAcceptedSource.XbarAcceptedSource.captured choices init start xs
      (F.Cycle (size xs)) before sample final view Init Earlier Reset Source.
     exact (conj Earlier (conj Eval (conj Reset (conj Source (Logic.eq_sym Captured))))).
   + have [old [oa [ob [oc [OldRoot _]]]]] := FakeCacheStateBits.FakeCacheStateBits.prefix
     choices init start xs Init before Earlier.
     have Current := field_value _ _ _ 3436%num (Fuint 3) [::a;b;c] Front
     ltac:(unfold K.frontier; by left).
     have Carry := FakeCacheStateRegister.FakeCacheStateRegister.current_carry view old OldRoot.
     have OldWord := Logic.eq_trans (Logic.eq_sym Carry) Current.
     have Nonzero := Logic.eq_trans (f_equal is_zero OldWord) OldBusy.
     have CurrentBusy := Logic.eq_trans (f_equal is_zero Current) OldBusy.
     have Held := FakeCacheSourceHold.FakeCacheSourceHold.cache_pending choices init start xs
      (F.Cycle (size xs)) before sample final view Init Earlier Reset CurrentBusy.
     have SourceCarry := XbarSourceRegister.XbarSourceRegister.current_carry view old OldRoot.
     have Same := Logic.eq_trans Held SourceCarry.
     rewrite Same.
     exact (extend choices start xs sample _ (IH before old Earlier OldRoot Nonzero)).
Qed.
Theorem observed choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 3436%num (lane_store view)) = false -> captured choices start xs (Store.acc 7196%num (lane_store view)).
Proof.
 move=> Init Trace Live.
 have [old [a [b [c [Root _]]]]] := FakeCacheStateBits.FakeCacheStateBits.prefix choices init start xs Init previous Trace.
 have Carry := FakeCacheStateRegister.FakeCacheStateRegister.current_carry view old Root.
 have Nonzero := Logic.eq_trans (Logic.eq_sym (f_equal is_zero Carry)) Live.
 have SourceCarry := XbarSourceRegister.XbarSourceRegister.current_carry view old Root.
 rewrite SourceCarry. exact (history choices init start xs Init previous old Trace Root Nonzero).
Qed.
Print Assumptions history.
Print Assumptions observed.
End FakeCacheSourceOrigin.
