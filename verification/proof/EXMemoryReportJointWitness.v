From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXMemoryReportJointHistory.
Module EXMemoryReportJointWitness.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module F:=LoFormalExpr.LoFormalExpr.
Lemma advance_cases k store tokens entry e : J.advance k store tokens entry=Some e ->
 entry=Some e \/
 (is_zero(Store.acc 2%num store)=true /\
 ((is_zero(Store.acc 1835%num store)=false /\ e=J.Capture k false store(T.ex_token tokens)) \/
  (is_zero(Store.acc 1835%num store)=true /\ is_zero(Store.acc 1852%num store)=false /\ e=J.Capture k true store(T.ex_token tokens)))).
Proof.
 unfold J.advance. intros Same.
 case Normal:(is_zero(Store.acc 2%num store)) in Same;last discriminate Same.
 case Read:(is_zero(Store.acc 1835%num store)) in Same.
 - case Write:(is_zero(Store.acc 1852%num store)) in Same.
   + exact(or_introl Same).
   + right. split;first exact Normal. right. inversion Same;subst e. repeat split;try assumption;reflexivity.
 - right. split;first exact Normal. left. inversion Same;subst e. split;[exact Read|reflexivity].
Qed.
Lemma record_issue_preserves_older k store origin id : id<k -> H.record_issue k store origin id=origin id.
Proof.
 intros Earlier. unfold H.record_issue.
 destruct(is_zero(Store.acc 8324%num store));first reflexivity.
 case Equal:(Nat.eqb id k);last reflexivity.
 apply Nat.eqb_eq in Equal. subst id. rewrite ltnn in Earlier. discriminate Earlier.
Qed.
Theorem capture_earlier choices k states tokens stores entry :
 J.history choices k states tokens stores entry ->
 forall e,entry=Some e -> J.capture_cycle e<k.
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry v0 v1 History IH Evaluate];intros e Same.
 - discriminate Same.
 - have [Old|[Normal [[Read New]|[Read [Write New]]]]]:=advance_cases _ _ _ _ _ Same.
   + exact(ltn_trans(IH e Old)(ltnSn k)).
   + subst e. exact(ltnSn k).
   + subst e. exact(ltnSn k).
Qed.
Definition capture_gate(e:J.capture):Prop :=
 is_zero(Store.acc 2%num(J.capture_store e))=true /\
 ((J.capture_write e=false /\ is_zero(Store.acc 1835%num(J.capture_store e))=false) \/
  (J.capture_write e=true /\ is_zero(Store.acc 1835%num(J.capture_store e))=true /\ is_zero(Store.acc 1852%num(J.capture_store e))=false)).
Definition witnessed choices (current_stores:nat->option Store.t)(e:J.capture):Prop :=
 exists older inputs states tokens origin,
 exists view:V.edge_view choices(F.Cycle(J.capture_cycle e))older inputs states,
 H.origin_history choices(J.capture_cycle e)states tokens origin /\
 J.capture_store e=L.lane_store view /\ J.capture_token e=T.ex_token tokens /\
 (forall id,id<J.capture_cycle e -> current_stores id=origin id) /\ capture_gate e.
Theorem same_history_capture_witness choices k states tokens stores entry :
 J.history choices k states tokens stores entry ->
 forall e,entry=Some e -> witnessed choices stores e.
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry v0 v1 History IH Evaluate];intros e Same.
 - discriminate Same.
 - have [Old|[Normal [[Read New]|[Read [Write New]]]]]:=advance_cases _ _ _ _ _ Same.
   + have Age:=capture_earlier _ _ _ _ _ _ History e Old.
     destruct(IH e Old) as [past [past_inputs [past_states [past_tokens [past_origin [past_view [Past [Store [Token [Maps Gate]]]]]]]]]].
     exists past,past_inputs,past_states,past_tokens,past_origin,past_view.
     split;first exact Past. split;first exact Store. split;first exact Token. split;last exact Gate.
     intros id Bound. rewrite (record_issue_preserves_older k _ _ id (ltn_trans Bound Age)). exact(Maps id Bound).
   + subst e. exists older,i0,s0,tokens,stores,v0.
     split;first exact(J.projects_same_origin _ _ _ _ _ _ History).
     split;first reflexivity. split;first reflexivity. split.
     * intros id Bound. exact(record_issue_preserves_older _ _ _ _ Bound).
     * split;first exact Normal. left. split;[reflexivity|exact Read].
   + subst e. exists older,i0,s0,tokens,stores,v0.
     split;first exact(J.projects_same_origin _ _ _ _ _ _ History).
     split;first reflexivity. split;first reflexivity. split.
     * intros id Bound. exact(record_issue_preserves_older _ _ _ _ Bound).
     * split;first exact Normal. right. split;first reflexivity. split;assumption.
Qed.
Lemma source_tokens choices k states tokens stores :
 H.origin_history choices k states tokens stores ->
 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices k states tokens.
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - exact(EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.history_first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact(EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.history_next choices k older i0 s0 i1 s1 tokens v0 v1 IH Evaluate).
Qed.
Lemma source_ex_bound choices k states tokens stores id :
 H.origin_history choices k states tokens stores ->T.ex_token tokens=Some id ->id<k.
Proof.
 intros History Slot.
 have [last [_ [Bound Rest]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k states tokens (source_tokens choices k states tokens stores History).
 unfold EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in Bound. rewrite Slot in Bound.
 apply/ltP. exact Bound.
Qed.
Theorem witnessed_token_bound choices stores e id :
 witnessed choices stores e ->J.capture_token e=Some id ->id<J.capture_cycle e.
Proof.
 intros [older [inputs [states [tokens [origin [view [History [Same [Token [Maps Gate]]]]]]]]]] Slot.
 rewrite Token in Slot. exact(source_ex_bound choices _ states tokens origin id History Slot).
Qed.
Print Assumptions witnessed_token_bound.
Print Assumptions capture_earlier.
Print Assumptions same_history_capture_witness.
End EXMemoryReportJointWitness.
