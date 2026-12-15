From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUMultiplierRequestGhost MDUMultiplierRequestValidity MDUMultiplierRegister44900 MDUMultiplierRegister44899 MDUMultiplierRegister44897 MDUMultiplierRegister44895 MDUMultiplierRegister44896 DUTMULFullProduct DUTMULProductInputs DUTMULFullPipelineArithmetic MUL64Arithmetic ParameterizedRFTransitionCone MDURequestControl.
Module MDUMultiplierRequestProduct.





Definition input left req:=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc(if left then 44400%num else 44398%num)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.launch req)).
Definition product req:=LoFirrtl.Sfull_mul(LoCircuit.LoCircuit.fit(Fsint 65)(input true req))(LoCircuit.LoCircuit.fit(Fsint 65)(input false req)).
Lemma product_width req:size(product req)= 130.
Proof. by rewrite /product LoFirrtl.size_Sfull_mul !NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_size. Qed.
Lemma product_fit req:LoCircuit.LoCircuit.fit(Fsint 130)(product req)=product req.
Proof. exact(NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ (product_width req)). Qed.
Definition data store pipe:Prop:=
 (forall req,NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 pipe=Some req ->Store.acc 44900%num store=input true req /\ Store.acc 44899%num store=input false req) /\
 (forall req,NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 pipe=Some req ->Store.acc 44897%num store=product req) /\
 (forall req,NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 pipe=Some req ->Store.acc 44895%num store=product req) /\
 (forall req,NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe=Some req ->Store.acc 44896%num store=product req).
Theorem history_data choices k states tokens stores pipe:
 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k states tokens stores pipe ->
 forall root,LoCircuit.LoCircuit.state_at[::]states=Some root ->data(LoCircuit.LoCircuit.current_values root)pipe.
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores pipe entry v0 v1 Past IH Entry Eval];intros root Root.
 - unfold data. cbn[NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.empty NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3]. split;first by intros req Bad;discriminate Bad.
   split;first by intros req Bad;discriminate Bad.
   split;intros req Bad;discriminate Bad.
 - have Same:root=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite Root in Other. exact(Some_inj Other). }
   subst root. have[D0[D1[D2 D3]]]:=IH _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   change(data(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance pipe entry)). unfold data. cbn[NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3]. split.
   + intros req New. rewrite New in Entry. have Launch:=proj1(proj2(proj2 Entry)).
     split;rewrite /input Launch.
     * exact(MDUMultiplierRegister44900.MDUMultiplierRegister44900.actual_current choices _ _ _ _ _ _ _ v0 v1).
     * exact(MDUMultiplierRegister44899.MDUMultiplierRegister44899.actual_current choices _ _ _ _ _ _ _ v0 v1).
   + split.
     * intros req At. have[Left Right]:=D0 req At.
       have[CL CR]:=DUTMULProductInputs.DUTMULProductInputs.actual_casts v0.
       rewrite(MDUMultiplierRegister44897.MDUMultiplierRegister44897.actual_current choices _ _ _ _ _ _ _ v0 v1)
       (DUTMULFullProduct.DUTMULFullProduct.actual_product v0)CL CR Left Right product_fit. reflexivity.
     * split.
       -- intros req At. rewrite(MDUMultiplierRegister44895.MDUMultiplierRegister44895.actual_current choices _ _ _ _ _ _ _ v0 v1)(D1 req At)product_fit. reflexivity.
       -- intros req At. rewrite(MDUMultiplierRegister44896.MDUMultiplierRegister44896.actual_current choices _ _ _ _ _ _ _ v0 v1)(D2 req At)product_fit. reflexivity.
Qed.
Theorem actual_output_product choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists req,k=(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.birth_cycle req).+4 /\ NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req /\ stores(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)=Some(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req) /\
 Store.acc 44441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 130)(product req).
Proof.
 move=>History Active. have[pipe Ghost]:=NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.from_origin choices k states tokens stores History.
 have[Q0[Q1[Q2 Q3]]]:=NutProof.MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_valid choices k states tokens stores pipe Ghost _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Sources:=NutProof.MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_sources choices k states tokens stores pipe Ghost.
 have[_[_[_ Age]]]:=NutProof.MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_ages choices k states tokens stores pipe Ghost.
 have[_[_[_ Product]]]:=history_data choices k states tokens stores pipe Ghost _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output view)Q3 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.fit_bit in Active.
 destruct(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe)as[req|]eqn:Slot;last discriminate Active.
 have Member:List.In(Some req)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries pipe).
 { unfold NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries. right;right;right;left. exact Slot. }
 have[Born At]:=Sources req Member. exists req. split;first exact(Age req Logic.eq_refl).
 split;first exact Born. split;first exact At.
 rewrite(DUTMULFullPipelineArithmetic.DUTMULFullPipelineArithmetic.actual_mul_output view)(Product req Logic.eq_refl). reflexivity.
Qed.
Print Assumptions history_data.
Print Assumptions actual_output_product.
End MDUMultiplierRequestProduct.
