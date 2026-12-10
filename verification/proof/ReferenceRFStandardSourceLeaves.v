From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers TypeFlowCertificates.
From NutProof Require ReferenceRFActiveEffectBindings DUTRawRegisterIndexSemantics ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ReferenceRFStandardSourceLeaves.
Lemma extract_zero hi word : extract hi 0 word=low (hi+1) word.
Proof. unfold extract. rewrite subn0. rewrite -{1}(size_low (hi+1) word). exact(high_size _). Qed.
Lemma extract_low hi lo width word : hi+1<=width -> extract hi lo(low width word)=extract hi lo word.
Proof. intro Bound. by rewrite /extract (low_low _ Bound). Qed.
Lemma fit_extract hi lo word : LoCircuit.LoCircuit.fit(Fuint(hi-lo+1))(extract hi lo word)=extract hi lo word.
Proof. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_extract _ _ _). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma actual_extract {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source hi lo position :
 reference_type_position_statement position=(@Snode VarOrder.T sink (@Eprim_unop VarOrder.T (Uextr hi lo)(@Eref VarOrder.T source))) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract hi lo(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Same Valid. have Member:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member position Valid. rewrite Same in Member.
 have Equation:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink (@Eprim_unop VarOrder.T (Uextr hi lo)(@Eref VarOrder.T source)) (type_source_snode_pending _ _ _ Member).
 rewrite (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] _ _ sink source hi lo Equation). exact(fit_extract _ _ _).
Qed.
Lemma leaf_40184 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40184%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40184%num) (34913%num) 19 15 (185,109) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34913%num) (14936%num) 19 0 (185,108) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40186 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40186%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40186%num) (34912%num) 19 15 (185,113) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34912%num) (14936%num) 19 0 (185,112) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40188 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40188%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40188%num) (34911%num) 19 15 (185,117) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34911%num) (14936%num) 19 0 (185,116) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40190 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40190%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40190%num) (34910%num) 19 15 (185,121) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34910%num) (14936%num) 19 0 (185,120) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40192 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40192%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40192%num) (34909%num) 19 15 (185,125) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34909%num) (14936%num) 19 0 (185,124) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40194 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40194%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40194%num) (34908%num) 19 15 (186,1) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34908%num) (14936%num) 19 0 (186,0) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40196 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40196%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40196%num) (34907%num) 19 15 (186,5) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34907%num) (14936%num) 19 0 (186,4) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40198 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40198%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40198%num) (34906%num) 19 15 (186,9) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34906%num) (14936%num) 19 0 (186,8) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40200 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40200%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40200%num) (34905%num) 19 15 (186,13) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34905%num) (14936%num) 19 0 (186,12) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40202 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40202%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40202%num) (34904%num) 19 15 (186,17) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34904%num) (14936%num) 19 0 (186,16) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40204 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40204%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40204%num) (34903%num) 19 15 (186,21) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34903%num) (14936%num) 19 0 (186,20) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40206 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40206%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40206%num) (34902%num) 19 15 (186,26) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34902%num) (36492%num) 19 0 (186,25) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36492%num) (14936%num) 24 0 (186,24) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40208 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40208%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40208%num) (34901%num) 19 15 (186,31) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34901%num) (36491%num) 19 0 (186,30) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36491%num) (14936%num) 24 0 (186,29) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40210 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40210%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40210%num) (34900%num) 19 15 (186,36) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34900%num) (36490%num) 19 0 (186,35) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36490%num) (14936%num) 24 0 (186,34) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40212 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40212%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40212%num) (34899%num) 19 15 (186,41) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34899%num) (36489%num) 19 0 (186,40) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36489%num) (14936%num) 24 0 (186,39) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40214 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40214%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40214%num) (34898%num) 19 15 (186,46) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34898%num) (36488%num) 19 0 (186,45) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36488%num) (14936%num) 24 0 (186,44) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40216 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40216%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40216%num) (34897%num) 19 15 (186,51) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34897%num) (36487%num) 19 0 (186,50) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36487%num) (14936%num) 24 0 (186,49) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40218 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40218%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40218%num) (34896%num) 19 15 (186,56) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34896%num) (36486%num) 19 0 (186,55) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36486%num) (14936%num) 24 0 (186,54) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40220 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40220%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40220%num) (34895%num) 19 15 (186,61) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34895%num) (36485%num) 19 0 (186,60) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36485%num) (14936%num) 24 0 (186,59) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40222 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40222%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40222%num) (34894%num) 19 15 (186,66) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34894%num) (36484%num) 19 0 (186,65) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36484%num) (14936%num) 24 0 (186,64) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40224 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40224%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40224%num) (34893%num) 19 15 (186,71) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34893%num) (36483%num) 19 0 (186,70) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36483%num) (14936%num) 24 0 (186,69) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40226 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40226%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40226%num) (34892%num) 19 15 (186,76) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34892%num) (36482%num) 19 0 (186,75) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36482%num) (14936%num) 24 0 (186,74) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40228 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40228%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40228%num) (34891%num) 19 15 (186,81) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34891%num) (36481%num) 19 0 (186,80) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36481%num) (14936%num) 24 0 (186,79) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40230 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40230%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40230%num) (34890%num) 19 15 (186,86) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34890%num) (36480%num) 19 0 (186,85) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36480%num) (14936%num) 24 0 (186,84) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40232 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40232%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40232%num) (23900%num) 11 7 (186,95) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (23900%num) (23901%num) 11 0 (186,94) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (23901%num) (23902%num) 12 0 (186,93) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (23902%num) (14936%num) 15 0 (186,92) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (12+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40234 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40234%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40234%num) (25082%num) 11 7 (186,99) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25082%num) (25083%num) 11 0 (186,98) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25083%num) (25084%num) 12 0 (186,97) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25084%num) (14936%num) 15 0 (186,96) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (12+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40236 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40236%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40236%num) (25095%num) 11 7 (186,105) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25095%num) (25096%num) 11 0 (186,104) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25096%num) (25097%num) 12 0 (186,103) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25097%num) (14936%num) 15 0 (186,102) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (12+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40238 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40238%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40238%num) (36479%num) 11 7 (186,116) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36479%num) (25752%num) 11 0 (186,115) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25752%num) (14936%num) 15 0 (186,114) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40240 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40240%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40240%num) (36478%num) 11 7 (186,127) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36478%num) (25827%num) 11 0 (186,126) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25827%num) (14936%num) 15 0 (186,125) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40242 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40242%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40242%num) (26252%num) 11 7 (187,14) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26252%num) (26253%num) 11 0 (187,13) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26253%num) (26254%num) 12 0 (187,12) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26254%num) (14936%num) 15 0 (187,11) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (12+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40244 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40244%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40244%num) (26378%num) 11 7 (187,25) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26378%num) (26379%num) 11 0 (187,24) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26379%num) (26380%num) 12 0 (187,23) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26380%num) (14936%num) 15 0 (187,22) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (12+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40246 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40246%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40246%num) (26505%num) 11 7 (187,39) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26505%num) (26506%num) 11 0 (187,38) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26506%num) (26507%num) 12 0 (187,37) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26507%num) (14936%num) 15 0 (187,36) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (12+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40248 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40248%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40248%num) (26599%num) 11 7 (187,56) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26599%num) (26600%num) 11 0 (187,55) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26600%num) (26601%num) 12 0 (187,54) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26601%num) (14936%num) 15 0 (187,53) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (12+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40250 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40250%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40250%num) (26677%num) 11 7 (187,65) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26677%num) (26678%num) 11 0 (187,64) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26678%num) (26679%num) 12 0 (187,63) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26679%num) (14936%num) 15 0 (187,62) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (12+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40252 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40252%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40252%num) (36477%num) 11 7 (187,73) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36477%num) (26802%num) 11 0 (187,72) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26802%num) (14936%num) 15 0 (187,71) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40254 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40254%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40254%num) (36476%num) 11 7 (187,81) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36476%num) (26813%num) 11 0 (187,80) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26813%num) (14936%num) 15 0 (187,79) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40256 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40256%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40256%num) (28093%num) 11 7 (187,85) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (28093%num) (28094%num) 11 0 (187,84) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (28094%num) (28095%num) 12 0 (187,83) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (28095%num) (14936%num) 15 0 (187,82) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 11 7 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (12+1) _ Logic.eq_refl).
 rewrite (extract_low 11 7 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40258 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40258%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40258%num) (39758%num) 19 15 (187,90) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39758%num) (36475%num) 19 0 (187,89) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36475%num) (14936%num) 24 0 (187,88) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40260 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40260%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40260%num) (34889%num) 19 15 (187,92) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34889%num) (14936%num) 19 0 (187,91) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40262 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40262%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40262%num) (34888%num) 19 15 (187,96) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34888%num) (14936%num) 19 0 (187,95) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40264 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40264%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40264%num) (34887%num) 19 15 (187,101) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34887%num) (36474%num) 19 0 (187,100) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36474%num) (14936%num) 24 0 (187,99) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40266 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40266%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40266%num) (34886%num) 19 15 (187,106) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34886%num) (36473%num) 19 0 (187,105) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36473%num) (14936%num) 24 0 (187,104) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40268 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40268%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40268%num) (34885%num) 19 15 (187,111) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34885%num) (36472%num) 19 0 (187,110) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36472%num) (14936%num) 24 0 (187,109) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40270 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40270%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40270%num) (34884%num) 19 15 (187,116) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34884%num) (36471%num) 19 0 (187,115) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36471%num) (14936%num) 24 0 (187,114) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40272 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40272%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40272%num) (34883%num) 19 15 (187,121) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34883%num) (36470%num) 19 0 (187,120) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36470%num) (14936%num) 24 0 (187,119) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40274 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40274%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40274%num) (34882%num) 19 15 (187,126) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34882%num) (36469%num) 19 0 (187,125) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36469%num) (14936%num) 24 0 (187,124) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40276 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40276%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40276%num) (34881%num) 19 15 (188,3) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34881%num) (36468%num) 19 0 (188,2) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36468%num) (14936%num) 24 0 (188,1) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40278 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40278%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40278%num) (34880%num) 19 15 (188,8) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34880%num) (36467%num) 19 0 (188,7) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36467%num) (14936%num) 24 0 (188,6) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40280 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40280%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40280%num) (34879%num) 19 15 (188,12) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34879%num) (14936%num) 19 0 (188,11) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40282 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40282%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40282%num) (34878%num) 19 15 (188,16) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34878%num) (14936%num) 19 0 (188,15) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40284 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40284%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40284%num) (34877%num) 19 15 (188,20) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34877%num) (14936%num) 19 0 (188,19) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40286 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40286%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40286%num) (34876%num) 19 15 (188,24) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34876%num) (14936%num) 19 0 (188,23) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40288 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40288%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40288%num) (34875%num) 19 15 (188,28) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34875%num) (14936%num) 19 0 (188,27) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40290 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40290%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40290%num) (34874%num) 19 15 (188,32) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34874%num) (14936%num) 19 0 (188,31) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40292 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40292%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40292%num) (34873%num) 19 15 (188,36) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34873%num) (14936%num) 19 0 (188,35) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40294 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40294%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40294%num) (34872%num) 19 15 (188,40) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34872%num) (14936%num) 19 0 (188,39) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40296 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40296%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40296%num) (34871%num) 19 15 (188,44) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34871%num) (14936%num) 19 0 (188,43) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40298 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40298%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40298%num) (34870%num) 19 15 (188,48) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34870%num) (14936%num) 19 0 (188,47) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40300 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40300%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40300%num) (39757%num) 19 15 (188,53) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39757%num) (36466%num) 19 0 (188,52) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36466%num) (14936%num) 24 0 (188,51) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40302 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40302%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40302%num) (39756%num) 19 15 (188,58) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39756%num) (36465%num) 19 0 (188,57) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36465%num) (14936%num) 24 0 (188,56) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40304 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40304%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40304%num) (39755%num) 19 15 (188,63) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39755%num) (36464%num) 19 0 (188,62) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36464%num) (14936%num) 24 0 (188,61) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40306 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40306%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40306%num) (34869%num) 19 15 (188,67) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34869%num) (14936%num) 19 0 (188,66) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40308 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40308%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40308%num) (34868%num) 19 15 (188,71) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34868%num) (14936%num) 19 0 (188,70) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40310 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40310%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40310%num) (34867%num) 19 15 (188,75) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34867%num) (14936%num) 19 0 (188,74) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40312 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40312%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40312%num) (34866%num) 19 15 (188,79) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34866%num) (14936%num) 19 0 (188,78) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40314 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40314%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40314%num) (34865%num) 19 15 (188,83) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34865%num) (14936%num) 19 0 (188,82) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40316 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40316%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40316%num) (39663%num) 19 15 (188,89) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39663%num) (36463%num) 19 0 (188,88) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36463%num) (39641%num) 24 0 (188,87) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39641%num) (14936%num) 30 0 (188,86) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40318 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40318%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40318%num) (39662%num) 19 15 (188,95) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39662%num) (36462%num) 19 0 (188,94) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36462%num) (39640%num) 24 0 (188,93) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39640%num) (14936%num) 30 0 (188,92) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40320 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40320%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40320%num) (39661%num) 19 15 (188,101) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39661%num) (36461%num) 19 0 (188,100) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36461%num) (39639%num) 24 0 (188,99) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39639%num) (14936%num) 30 0 (188,98) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40322 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40322%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40322%num) (39660%num) 19 15 (188,107) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39660%num) (36460%num) 19 0 (188,106) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36460%num) (39638%num) 24 0 (188,105) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39638%num) (14936%num) 30 0 (188,104) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40324 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40324%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40324%num) (39659%num) 19 15 (188,113) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39659%num) (36459%num) 19 0 (188,112) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36459%num) (39637%num) 24 0 (188,111) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39637%num) (14936%num) 30 0 (188,110) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40326 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40326%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40326%num) (39658%num) 19 15 (188,119) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39658%num) (36458%num) 19 0 (188,118) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36458%num) (39636%num) 24 0 (188,117) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39636%num) (14936%num) 30 0 (188,116) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40328 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40328%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40328%num) (34864%num) 19 15 (188,123) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34864%num) (14936%num) 19 0 (188,122) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40330 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40330%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40330%num) (34862%num) 19 15 (189,0) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34862%num) (36457%num) 19 0 (188,127) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36457%num) (14936%num) 24 0 (188,126) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40332 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40332%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40332%num) (34861%num) 19 15 (189,5) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34861%num) (36456%num) 19 0 (189,4) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36456%num) (14936%num) 24 0 (189,3) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40334 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40334%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40334%num) (34860%num) 19 15 (189,10) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34860%num) (36455%num) 19 0 (189,9) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36455%num) (14936%num) 24 0 (189,8) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40336 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40336%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40336%num) (34859%num) 19 15 (189,15) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34859%num) (36454%num) 19 0 (189,14) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36454%num) (14936%num) 24 0 (189,13) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40338 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40338%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40338%num) (34858%num) 19 15 (189,20) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34858%num) (36453%num) 19 0 (189,19) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36453%num) (14936%num) 24 0 (189,18) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40340 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40340%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40340%num) (34857%num) 19 15 (189,25) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34857%num) (36452%num) 19 0 (189,24) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36452%num) (14936%num) 24 0 (189,23) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40342 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40342%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40342%num) (34856%num) 19 15 (189,30) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34856%num) (36451%num) 19 0 (189,29) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36451%num) (14936%num) 24 0 (189,28) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40344 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40344%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40344%num) (34855%num) 19 15 (189,35) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34855%num) (36450%num) 19 0 (189,34) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36450%num) (14936%num) 24 0 (189,33) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40346 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40346%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40346%num) (34854%num) 19 15 (189,40) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34854%num) (36449%num) 19 0 (189,39) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36449%num) (14936%num) 24 0 (189,38) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40348 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40348%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40348%num) (34853%num) 19 15 (189,45) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34853%num) (36448%num) 19 0 (189,44) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36448%num) (14936%num) 24 0 (189,43) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 rewrite (extract_low 19 15 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40350 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40350%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40350%num) (34852%num) 19 15 (189,49) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34852%num) (14936%num) 19 0 (189,48) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40352 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40352%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40352%num) (34851%num) 19 15 (189,53) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34851%num) (14936%num) 19 0 (189,52) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40354 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40354%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40354%num) (34850%num) 19 15 (189,57) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34850%num) (14936%num) 19 0 (189,56) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40356 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40356%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40356%num) (34849%num) 19 15 (189,61) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34849%num) (14936%num) 19 0 (189,60) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40358 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40358%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40358%num) (34848%num) 19 15 (189,65) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34848%num) (14936%num) 19 0 (189,64) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40360 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40360%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40360%num) (34847%num) 19 15 (189,69) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34847%num) (14936%num) 19 0 (189,68) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40362 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40362%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40362%num) (34846%num) 19 15 (189,73) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34846%num) (14936%num) 19 0 (189,72) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40364 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40364%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40364%num) (34845%num) 19 15 (189,77) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34845%num) (14936%num) 19 0 (189,76) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_40365 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (40365%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (40365%num) (34918%num) 19 15 (189,81) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (34918%num) (14936%num) 19 0 (189,80) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 19 15 (19+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36356 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36356%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36356%num) (36492%num) 24 20 (222,104) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36492%num) (14936%num) 24 0 (186,24) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36358 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36358%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36358%num) (36491%num) 24 20 (222,105) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36491%num) (14936%num) 24 0 (186,29) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36360 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36360%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36360%num) (36490%num) 24 20 (222,106) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36490%num) (14936%num) 24 0 (186,34) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36362 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36362%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36362%num) (36489%num) 24 20 (222,107) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36489%num) (14936%num) 24 0 (186,39) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36364 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36364%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36364%num) (36488%num) 24 20 (222,108) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36488%num) (14936%num) 24 0 (186,44) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36366 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36366%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36366%num) (36487%num) 24 20 (222,109) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36487%num) (14936%num) 24 0 (186,49) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36368 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36368%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36368%num) (36486%num) 24 20 (222,110) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36486%num) (14936%num) 24 0 (186,54) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36370 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36370%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36370%num) (36485%num) 24 20 (222,111) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36485%num) (14936%num) 24 0 (186,59) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36372 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36372%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36372%num) (36484%num) 24 20 (222,112) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36484%num) (14936%num) 24 0 (186,64) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36374 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36374%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36374%num) (36483%num) 24 20 (222,113) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36483%num) (14936%num) 24 0 (186,69) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36376 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36376%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36376%num) (36482%num) 24 20 (222,114) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36482%num) (14936%num) 24 0 (186,74) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36378 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36378%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36378%num) (36481%num) 24 20 (222,115) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36481%num) (14936%num) 24 0 (186,79) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36380 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36380%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36380%num) (36480%num) 24 20 (222,116) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36480%num) (14936%num) 24 0 (186,84) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36382 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36382%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36382%num) (24773%num) 6 2 (222,120) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (24773%num) (24774%num) 6 0 (222,119) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (24774%num) (24775%num) 12 0 (222,118) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (24775%num) (14936%num) 15 0 (222,117) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 6 2 (6+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (12+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36384 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36384%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36384%num) (25751%num) 6 2 (222,122) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25751%num) (36479%num) 6 0 (222,121) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36479%num) (25752%num) 11 0 (186,115) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25752%num) (14936%num) 15 0 (186,114) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 6 2 (6+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36386 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36386%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36386%num) (25826%num) 6 2 (222,124) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25826%num) (36478%num) 6 0 (222,123) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36478%num) (25827%num) 11 0 (186,126) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (25827%num) (14936%num) 15 0 (186,125) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 6 2 (6+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36388 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36388%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36388%num) (26801%num) 6 2 (222,126) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26801%num) (36477%num) 6 0 (222,125) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36477%num) (26802%num) 11 0 (187,72) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26802%num) (14936%num) 15 0 (187,71) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 6 2 (6+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36390 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36390%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36390%num) (26812%num) 6 2 (223,0) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26812%num) (36476%num) 6 0 (222,127) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36476%num) (26813%num) 11 0 (187,80) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (26813%num) (14936%num) 15 0 (187,79) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 6 2 (6+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (11+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36392 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36392%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36392%num) (27785%num) 6 2 (223,4) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (27785%num) (27786%num) 6 0 (223,3) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (27786%num) (27787%num) 12 0 (223,2) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (27787%num) (14936%num) 15 0 (223,1) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 6 2 (6+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (12+1) _ Logic.eq_refl).
 rewrite (extract_low 6 2 (15+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36394 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36394%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36394%num) (36475%num) 24 20 (223,5) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36475%num) (14936%num) 24 0 (187,88) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36396 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36396%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36396%num) (36474%num) 24 20 (223,6) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36474%num) (14936%num) 24 0 (187,99) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36398 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36398%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36398%num) (36473%num) 24 20 (223,7) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36473%num) (14936%num) 24 0 (187,104) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36400 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36400%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36400%num) (36472%num) 24 20 (223,8) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36472%num) (14936%num) 24 0 (187,109) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36402 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36402%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36402%num) (36471%num) 24 20 (223,9) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36471%num) (14936%num) 24 0 (187,114) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36404 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36404%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36404%num) (36470%num) 24 20 (223,10) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36470%num) (14936%num) 24 0 (187,119) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36406 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36406%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36406%num) (36469%num) 24 20 (223,11) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36469%num) (14936%num) 24 0 (187,124) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36408 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36408%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36408%num) (36468%num) 24 20 (223,12) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36468%num) (14936%num) 24 0 (188,1) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36410 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36410%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36410%num) (36467%num) 24 20 (223,13) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36467%num) (14936%num) 24 0 (188,6) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36412 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36412%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36412%num) (36466%num) 24 20 (223,14) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36466%num) (14936%num) 24 0 (188,51) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36414 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36414%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36414%num) (36465%num) 24 20 (223,15) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36465%num) (14936%num) 24 0 (188,56) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36416 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36416%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36416%num) (36464%num) 24 20 (223,16) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36464%num) (14936%num) 24 0 (188,61) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36418 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36418%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36418%num) (36463%num) 24 20 (223,17) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36463%num) (39641%num) 24 0 (188,87) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39641%num) (14936%num) 30 0 (188,86) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 24 20 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36420 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36420%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36420%num) (36462%num) 24 20 (223,18) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36462%num) (39640%num) 24 0 (188,93) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39640%num) (14936%num) 30 0 (188,92) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 24 20 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36422 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36422%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36422%num) (36461%num) 24 20 (223,19) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36461%num) (39639%num) 24 0 (188,99) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39639%num) (14936%num) 30 0 (188,98) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 24 20 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36424 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36424%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36424%num) (36460%num) 24 20 (223,20) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36460%num) (39638%num) 24 0 (188,105) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39638%num) (14936%num) 30 0 (188,104) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 24 20 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36426 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36426%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36426%num) (36459%num) 24 20 (223,21) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36459%num) (39637%num) 24 0 (188,111) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39637%num) (14936%num) 30 0 (188,110) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 24 20 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36428 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36428%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36428%num) (36458%num) 24 20 (223,22) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36458%num) (39636%num) 24 0 (188,117) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (39636%num) (14936%num) 30 0 (188,116) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 rewrite (extract_low 24 20 (30+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36430 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36430%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36430%num) (36457%num) 24 20 (223,23) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36457%num) (14936%num) 24 0 (188,126) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36432 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36432%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36432%num) (36456%num) 24 20 (223,24) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36456%num) (14936%num) 24 0 (189,3) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36434 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36434%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36434%num) (36455%num) 24 20 (223,25) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36455%num) (14936%num) 24 0 (189,8) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36436 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36436%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36436%num) (36454%num) 24 20 (223,26) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36454%num) (14936%num) 24 0 (189,13) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36438 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36438%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36438%num) (36453%num) 24 20 (223,27) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36453%num) (14936%num) 24 0 (189,18) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36440 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36440%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36440%num) (36452%num) 24 20 (223,28) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36452%num) (14936%num) 24 0 (189,23) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36442 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36442%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36442%num) (36451%num) 24 20 (223,29) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36451%num) (14936%num) 24 0 (189,28) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36444 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36444%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36444%num) (36450%num) 24 20 (223,30) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36450%num) (14936%num) 24 0 (189,33) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36446 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36446%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36446%num) (36449%num) 24 20 (223,31) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36449%num) (14936%num) 24 0 (189,38) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_36447 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (36447%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (actual_extract view (36447%num) (36448%num) 24 20 (223,32) Logic.eq_refl Logic.eq_refl).
 rewrite (actual_extract view (36448%num) (14936%num) 24 0 (189,43) Logic.eq_refl Logic.eq_refl).
 rewrite !extract_zero.
 rewrite (extract_low 24 20 (24+1) _ Logic.eq_refl).
 reflexivity.
Qed.
Definition leaves : seq(VarOrder.T*nat*nat) := [::((40184%num),19,15);((40186%num),19,15);((40188%num),19,15);((40190%num),19,15);((40192%num),19,15);((40194%num),19,15);((40196%num),19,15);((40198%num),19,15);((40200%num),19,15);((40202%num),19,15);((40204%num),19,15);((40206%num),19,15);((40208%num),19,15);((40210%num),19,15);((40212%num),19,15);((40214%num),19,15);((40216%num),19,15);((40218%num),19,15);((40220%num),19,15);((40222%num),19,15);((40224%num),19,15);((40226%num),19,15);((40228%num),19,15);((40230%num),19,15);((40232%num),11,7);((40234%num),11,7);((40236%num),11,7);((40238%num),11,7);((40240%num),11,7);((40242%num),11,7);((40244%num),11,7);((40246%num),11,7);((40248%num),11,7);((40250%num),11,7);((40252%num),11,7);((40254%num),11,7);((40256%num),11,7);((40258%num),19,15);((40260%num),19,15);((40262%num),19,15);((40264%num),19,15);((40266%num),19,15);((40268%num),19,15);((40270%num),19,15);((40272%num),19,15);((40274%num),19,15);((40276%num),19,15);((40278%num),19,15);((40280%num),19,15);((40282%num),19,15);((40284%num),19,15);((40286%num),19,15);((40288%num),19,15);((40290%num),19,15);((40292%num),19,15);((40294%num),19,15);((40296%num),19,15);((40298%num),19,15);((40300%num),19,15);((40302%num),19,15);((40304%num),19,15);((40306%num),19,15);((40308%num),19,15);((40310%num),19,15);((40312%num),19,15);((40314%num),19,15);((40316%num),19,15);((40318%num),19,15);((40320%num),19,15);((40322%num),19,15);((40324%num),19,15);((40326%num),19,15);((40328%num),19,15);((40330%num),19,15);((40332%num),19,15);((40334%num),19,15);((40336%num),19,15);((40338%num),19,15);((40340%num),19,15);((40342%num),19,15);((40344%num),19,15);((40346%num),19,15);((40348%num),19,15);((40350%num),19,15);((40352%num),19,15);((40354%num),19,15);((40356%num),19,15);((40358%num),19,15);((40360%num),19,15);((40362%num),19,15);((40364%num),19,15);((40365%num),19,15);((36356%num),24,20);((36358%num),24,20);((36360%num),24,20);((36362%num),24,20);((36364%num),24,20);((36366%num),24,20);((36368%num),24,20);((36370%num),24,20);((36372%num),24,20);((36374%num),24,20);((36376%num),24,20);((36378%num),24,20);((36380%num),24,20);((36382%num),6,2);((36384%num),6,2);((36386%num),6,2);((36388%num),6,2);((36390%num),6,2);((36392%num),6,2);((36394%num),24,20);((36396%num),24,20);((36398%num),24,20);((36400%num),24,20);((36402%num),24,20);((36404%num),24,20);((36406%num),24,20);((36408%num),24,20);((36410%num),24,20);((36412%num),24,20);((36414%num),24,20);((36416%num),24,20);((36418%num),24,20);((36420%num),24,20);((36422%num),24,20);((36424%num),24,20);((36426%num),24,20);((36428%num),24,20);((36430%num),24,20);((36432%num),24,20);((36434%num),24,20);((36436%num),24,20);((36438%num),24,20);((36440%num),24,20);((36442%num),24,20);((36444%num),24,20);((36446%num),24,20);((36447%num),24,20)].
Theorem all_leaves {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall(fun row=>Store.acc row.1.1(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract row.1.2 row.2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))) leaves.
Proof.
 unfold leaves.
 apply List.Forall_cons; first exact(leaf_40184 view).
 apply List.Forall_cons; first exact(leaf_40186 view).
 apply List.Forall_cons; first exact(leaf_40188 view).
 apply List.Forall_cons; first exact(leaf_40190 view).
 apply List.Forall_cons; first exact(leaf_40192 view).
 apply List.Forall_cons; first exact(leaf_40194 view).
 apply List.Forall_cons; first exact(leaf_40196 view).
 apply List.Forall_cons; first exact(leaf_40198 view).
 apply List.Forall_cons; first exact(leaf_40200 view).
 apply List.Forall_cons; first exact(leaf_40202 view).
 apply List.Forall_cons; first exact(leaf_40204 view).
 apply List.Forall_cons; first exact(leaf_40206 view).
 apply List.Forall_cons; first exact(leaf_40208 view).
 apply List.Forall_cons; first exact(leaf_40210 view).
 apply List.Forall_cons; first exact(leaf_40212 view).
 apply List.Forall_cons; first exact(leaf_40214 view).
 apply List.Forall_cons; first exact(leaf_40216 view).
 apply List.Forall_cons; first exact(leaf_40218 view).
 apply List.Forall_cons; first exact(leaf_40220 view).
 apply List.Forall_cons; first exact(leaf_40222 view).
 apply List.Forall_cons; first exact(leaf_40224 view).
 apply List.Forall_cons; first exact(leaf_40226 view).
 apply List.Forall_cons; first exact(leaf_40228 view).
 apply List.Forall_cons; first exact(leaf_40230 view).
 apply List.Forall_cons; first exact(leaf_40232 view).
 apply List.Forall_cons; first exact(leaf_40234 view).
 apply List.Forall_cons; first exact(leaf_40236 view).
 apply List.Forall_cons; first exact(leaf_40238 view).
 apply List.Forall_cons; first exact(leaf_40240 view).
 apply List.Forall_cons; first exact(leaf_40242 view).
 apply List.Forall_cons; first exact(leaf_40244 view).
 apply List.Forall_cons; first exact(leaf_40246 view).
 apply List.Forall_cons; first exact(leaf_40248 view).
 apply List.Forall_cons; first exact(leaf_40250 view).
 apply List.Forall_cons; first exact(leaf_40252 view).
 apply List.Forall_cons; first exact(leaf_40254 view).
 apply List.Forall_cons; first exact(leaf_40256 view).
 apply List.Forall_cons; first exact(leaf_40258 view).
 apply List.Forall_cons; first exact(leaf_40260 view).
 apply List.Forall_cons; first exact(leaf_40262 view).
 apply List.Forall_cons; first exact(leaf_40264 view).
 apply List.Forall_cons; first exact(leaf_40266 view).
 apply List.Forall_cons; first exact(leaf_40268 view).
 apply List.Forall_cons; first exact(leaf_40270 view).
 apply List.Forall_cons; first exact(leaf_40272 view).
 apply List.Forall_cons; first exact(leaf_40274 view).
 apply List.Forall_cons; first exact(leaf_40276 view).
 apply List.Forall_cons; first exact(leaf_40278 view).
 apply List.Forall_cons; first exact(leaf_40280 view).
 apply List.Forall_cons; first exact(leaf_40282 view).
 apply List.Forall_cons; first exact(leaf_40284 view).
 apply List.Forall_cons; first exact(leaf_40286 view).
 apply List.Forall_cons; first exact(leaf_40288 view).
 apply List.Forall_cons; first exact(leaf_40290 view).
 apply List.Forall_cons; first exact(leaf_40292 view).
 apply List.Forall_cons; first exact(leaf_40294 view).
 apply List.Forall_cons; first exact(leaf_40296 view).
 apply List.Forall_cons; first exact(leaf_40298 view).
 apply List.Forall_cons; first exact(leaf_40300 view).
 apply List.Forall_cons; first exact(leaf_40302 view).
 apply List.Forall_cons; first exact(leaf_40304 view).
 apply List.Forall_cons; first exact(leaf_40306 view).
 apply List.Forall_cons; first exact(leaf_40308 view).
 apply List.Forall_cons; first exact(leaf_40310 view).
 apply List.Forall_cons; first exact(leaf_40312 view).
 apply List.Forall_cons; first exact(leaf_40314 view).
 apply List.Forall_cons; first exact(leaf_40316 view).
 apply List.Forall_cons; first exact(leaf_40318 view).
 apply List.Forall_cons; first exact(leaf_40320 view).
 apply List.Forall_cons; first exact(leaf_40322 view).
 apply List.Forall_cons; first exact(leaf_40324 view).
 apply List.Forall_cons; first exact(leaf_40326 view).
 apply List.Forall_cons; first exact(leaf_40328 view).
 apply List.Forall_cons; first exact(leaf_40330 view).
 apply List.Forall_cons; first exact(leaf_40332 view).
 apply List.Forall_cons; first exact(leaf_40334 view).
 apply List.Forall_cons; first exact(leaf_40336 view).
 apply List.Forall_cons; first exact(leaf_40338 view).
 apply List.Forall_cons; first exact(leaf_40340 view).
 apply List.Forall_cons; first exact(leaf_40342 view).
 apply List.Forall_cons; first exact(leaf_40344 view).
 apply List.Forall_cons; first exact(leaf_40346 view).
 apply List.Forall_cons; first exact(leaf_40348 view).
 apply List.Forall_cons; first exact(leaf_40350 view).
 apply List.Forall_cons; first exact(leaf_40352 view).
 apply List.Forall_cons; first exact(leaf_40354 view).
 apply List.Forall_cons; first exact(leaf_40356 view).
 apply List.Forall_cons; first exact(leaf_40358 view).
 apply List.Forall_cons; first exact(leaf_40360 view).
 apply List.Forall_cons; first exact(leaf_40362 view).
 apply List.Forall_cons; first exact(leaf_40364 view).
 apply List.Forall_cons; first exact(leaf_40365 view).
 apply List.Forall_cons; first exact(leaf_36356 view).
 apply List.Forall_cons; first exact(leaf_36358 view).
 apply List.Forall_cons; first exact(leaf_36360 view).
 apply List.Forall_cons; first exact(leaf_36362 view).
 apply List.Forall_cons; first exact(leaf_36364 view).
 apply List.Forall_cons; first exact(leaf_36366 view).
 apply List.Forall_cons; first exact(leaf_36368 view).
 apply List.Forall_cons; first exact(leaf_36370 view).
 apply List.Forall_cons; first exact(leaf_36372 view).
 apply List.Forall_cons; first exact(leaf_36374 view).
 apply List.Forall_cons; first exact(leaf_36376 view).
 apply List.Forall_cons; first exact(leaf_36378 view).
 apply List.Forall_cons; first exact(leaf_36380 view).
 apply List.Forall_cons; first exact(leaf_36382 view).
 apply List.Forall_cons; first exact(leaf_36384 view).
 apply List.Forall_cons; first exact(leaf_36386 view).
 apply List.Forall_cons; first exact(leaf_36388 view).
 apply List.Forall_cons; first exact(leaf_36390 view).
 apply List.Forall_cons; first exact(leaf_36392 view).
 apply List.Forall_cons; first exact(leaf_36394 view).
 apply List.Forall_cons; first exact(leaf_36396 view).
 apply List.Forall_cons; first exact(leaf_36398 view).
 apply List.Forall_cons; first exact(leaf_36400 view).
 apply List.Forall_cons; first exact(leaf_36402 view).
 apply List.Forall_cons; first exact(leaf_36404 view).
 apply List.Forall_cons; first exact(leaf_36406 view).
 apply List.Forall_cons; first exact(leaf_36408 view).
 apply List.Forall_cons; first exact(leaf_36410 view).
 apply List.Forall_cons; first exact(leaf_36412 view).
 apply List.Forall_cons; first exact(leaf_36414 view).
 apply List.Forall_cons; first exact(leaf_36416 view).
 apply List.Forall_cons; first exact(leaf_36418 view).
 apply List.Forall_cons; first exact(leaf_36420 view).
 apply List.Forall_cons; first exact(leaf_36422 view).
 apply List.Forall_cons; first exact(leaf_36424 view).
 apply List.Forall_cons; first exact(leaf_36426 view).
 apply List.Forall_cons; first exact(leaf_36428 view).
 apply List.Forall_cons; first exact(leaf_36430 view).
 apply List.Forall_cons; first exact(leaf_36432 view).
 apply List.Forall_cons; first exact(leaf_36434 view).
 apply List.Forall_cons; first exact(leaf_36436 view).
 apply List.Forall_cons; first exact(leaf_36438 view).
 apply List.Forall_cons; first exact(leaf_36440 view).
 apply List.Forall_cons; first exact(leaf_36442 view).
 apply List.Forall_cons; first exact(leaf_36444 view).
 apply List.Forall_cons; first exact(leaf_36446 view).
 apply List.Forall_cons; first exact(leaf_36447 view).
 constructor.
Qed.
Print Assumptions all_leaves.
End ReferenceRFStandardSourceLeaves.
