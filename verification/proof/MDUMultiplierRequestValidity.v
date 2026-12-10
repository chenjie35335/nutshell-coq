From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUMultiplierRequestGhost MDUMultiplierFirstCycle MDUMultiplierRegister44893 MDUMultiplierRegister44892 MDUMultiplierRegister44890 MDUMultiplierRegister44891 MDURequestControl EXIssueHistoryPrefix.
Module MDUMultiplierRequestValidity.
Import MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.
Definition valid store pipe:Prop:=
 Store.acc 44893%num store=[::occupied(stage0 pipe)] /\
 Store.acc 44892%num store=[::occupied(stage1 pipe)] /\
 Store.acc 44890%num store=[::occupied(stage2 pipe)] /\
 Store.acc 44891%num store=[::occupied(stage3 pipe)].
Definition sources choices stores pipe:Prop:=forall req,List.In(Some req)(entries pipe)->born choices req /\ stores(request_owner req)=Some(issue req).
Definition ages k pipe:Prop:=
 (forall req,stage0 pipe=Some req ->k=(birth_cycle req).+1) /\
 (forall req,stage1 pipe=Some req ->k=(birth_cycle req).+2) /\
 (forall req,stage2 pipe=Some req ->k=(birth_cycle req).+3) /\
 (forall req,stage3 pipe=Some req ->k=(birth_cycle req).+4).
Theorem history_valid choices k states tokens stores pipe:
 history choices k states tokens stores pipe ->
 forall root,LoCircuit.LoCircuit.state_at[::]states=Some root ->valid(LoCircuit.LoCircuit.current_values root)pipe.
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores pipe entry v0 v1 Past IH Entry Eval];intros root Root.
 - have Same:root=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. exact(Some_inj Other). }
   subst root. have Zero:=MDUMultiplierFirstCycle.MDUMultiplierFirstCycle.control_zero choices ii initial _ inputs states view Init.
   unfold valid. cbn[empty stage0 stage1 stage2 stage3 occupied]. tauto.
 - have Same:root=ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite Root in Other. exact(Some_inj Other). }
   subst root. have[Q0[Q1[Q2 Q3]]]:=IH _(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   have Fire:=proj1 Entry.
   unfold valid. cbn[advance stage0 stage1 stage2 stage3]. split.
   + rewrite(MDUMultiplierRegister44893.MDUMultiplierRegister44893.actual_current choices _ _ _ _ _ _ _ v0 v1). exact Fire.
   + split.
     * rewrite(MDUMultiplierRegister44892.MDUMultiplierRegister44892.actual_current choices _ _ _ _ _ _ _ v0 v1)Q0 fit_bit. reflexivity.
     * split.
       -- rewrite(MDUMultiplierRegister44890.MDUMultiplierRegister44890.actual_current choices _ _ _ _ _ _ _ v0 v1)Q1 fit_bit. reflexivity.
       -- rewrite(MDUMultiplierRegister44891.MDUMultiplierRegister44891.actual_current choices _ _ _ _ _ _ _ v0 v1)Q2 fit_bit. reflexivity.
Qed.
Theorem history_sources choices k states tokens stores pipe:
 history choices k states tokens stores pipe ->sources choices stores pipe.
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores pipe entry v0 v1 Past IH Entry Eval].
 - move=>req Member. cbn[entries empty]in Member. destruct Member as[Bad|[Bad|[Bad|[Bad|Impossible]]]];try discriminate Bad;contradiction.
 - move=>req Member.
   have Split:entry=Some req \/List.In(Some req)(entries pipe).
   { cbn[entries advance List.In]in Member. cbn[entries List.In]. tauto. }
   have H:=projects choices k s0 tokens stores pipe Past.
   destruct Split as[New|Old].
   + rewrite New in Entry. have Birth:=proj2 Entry. have Saved:=Birth.
     unfold birth_facts in Birth. destruct Birth as[Cycle[Launch[Slot[At Rest]]]].
     split.
     * exists k,s0,tokens,stores,older,i0,v0. exact(conj H Saved).
     * have Bound:=EXIssueHistoryPrefix.EXIssueHistoryPrefix.recorded_before choices k s0 tokens stores H(request_owner req)(issue req)At.
       rewrite(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores(request_owner req)Bound). exact At.
   + have[Born At]:=IH req Old. split;first exact Born.
     have Bound:=EXIssueHistoryPrefix.EXIssueHistoryPrefix.recorded_before choices k s0 tokens stores H(request_owner req)(issue req)At.
     rewrite(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores(request_owner req)Bound). exact At.
Qed.
Theorem history_ages choices k states tokens stores pipe:
 history choices k states tokens stores pipe ->ages k pipe.
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores pipe entry v0 v1 Past IH Entry Eval].
 - unfold ages. cbn[empty stage0 stage1 stage2 stage3]. repeat split;intros req Bad;discriminate Bad.
 - destruct IH as[A0[A1[A2 A3]]]. unfold ages. cbn[advance stage0 stage1 stage2 stage3]. split.
   + intros req New. rewrite New in Entry. have Cycle:=proj1(proj2 Entry). by rewrite Cycle.
   + split.
     * intros req At. by rewrite(A0 req At).
     * split.
       -- intros req At. by rewrite(A1 req At).
       -- intros req At. by rewrite(A2 req At).
Qed.
Theorem actual_output_request choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists req,k=(birth_cycle req).+4 /\ born choices req /\ stores(request_owner req)=Some(issue req).
Proof.
 move=>History Active. have[pipe Ghost]:=from_origin choices k states tokens stores History.
 have[Q0[Q1[Q2 Q3]]]:=history_valid choices k states tokens stores pipe Ghost _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Sources:=history_sources choices k states tokens stores pipe Ghost.
 have[_[_[_ A3]]]:=history_ages choices k states tokens stores pipe Ghost.
 rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output view)Q3 fit_bit in Active.
 destruct(stage3 pipe)as[req|]eqn:Slot;last discriminate Active.
 have Member:List.In(Some req)(entries pipe).
 { unfold entries. right;right;right;left. exact Slot. }
 have[Born At]:=Sources req Member. exists req. exact(conj(A3 req Logic.eq_refl)(conj Born At)).
Qed.
Print Assumptions history_valid.
Print Assumptions history_sources.
Print Assumptions history_ages.
Print Assumptions actual_output_request.
End MDUMultiplierRequestValidity.
