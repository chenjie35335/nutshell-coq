From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates LoExpressionFacts.
From NutProof Require DUTMemoryCPURequestBindings DUTMemoryArbiterCacheStep DUTMemoryArbiterHandshake.
Module DUTMemoryCPURequestRoute.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.control_equation_pending;cbn[DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type_7258:TE.vtyp 7258%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.initial_7258.
 - exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.frame_7258. Qed.
Lemma type_7204:TE.vtyp 7204%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.initial_7204.
 - exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.frame_7204. Qed.
Lemma type_7210:TE.vtyp 7210%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.initial_7210.
 - exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.frame_7210. Qed.
Lemma type_7216:TE.vtyp 7216%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.initial_7216.
 - exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.frame_7216. Qed.
Lemma type_7222:TE.vtyp 7222%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.initial_7222.
 - exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.frame_7222. Qed.
Lemma type_7268:TE.vtyp 7268%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.initial_7268.
 - exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.frame_7268. Qed.
Lemma type_270:TE.vtyp 270%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.initial_270.
 - exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.frame_270. Qed.
Lemma type_269:TE.vtyp 269%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.initial_269.
 - exact DUTMemoryCPURequestBindings.DUTMemoryCPURequestBindings.frame_269. Qed.
Lemma alias_7258:Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7279%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7258%num 7279%num 2 ltac:(member)type_7258). Qed.
Lemma alias_7268:Store.acc 7268%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7285%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7268%num 7285%num 1 ltac:(member)type_7268). Qed.
Lemma alias_7222:Store.acc 7222%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 270%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7222%num 270%num 1 ltac:(member)type_7222). Qed.
Lemma alias_270:Store.acc 270%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 270%num 269%num 1 ltac:(member)type_270). Qed.
Theorem chosen_zero_route :LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false;false] ->Store.acc 7268%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Fitted.
 have Stable:LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite alias_7258 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have Chosen:Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false] by rewrite -Stable.
 have N7339:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7339%num (@Evalidif VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 7258%num))(@Eref VarOrder.T 7222%num))ltac:(member).
 have T7339:=proj1 N7339. change(TE.vtyp 7339%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.vtyp 7222%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))in T7339. rewrite type_7222 in T7339.
 destruct N7339 as[_[word[Eval A7339]]].
 cbn[LoFormalExpr.LoFormalExpr.formal_value LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr]in Eval.
 rewrite type_7258 Chosen in Eval.
 change(Some(Store.acc 7222%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Eval.
 have Equal:=Some_inj Eval. subst word.
 change(Store.acc 7339%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 7222%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 7222%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7339. rewrite type_7222 in A7339.
 have N7338:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7338%num (@Emux VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 7258%num))(@Eref VarOrder.T 7216%num)(@Eref VarOrder.T 7339%num))ltac:(member).
 have T7338:=proj1 N7338. cbn[LoFirrtl.type_of_fexpr]in T7338. rewrite type_7216 T7339 in T7338.
 have [_ A7338]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7338 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7338. cbn[LoFirrtl.type_of_fexpr]in A7338. rewrite type_7216 T7339 in A7338.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7338. cbn[LoFirrtl.type_of_fexpr]in A7338. rewrite type_7258 Chosen in A7338.
 rewrite ?zext0 in A7338.
 change(Store.acc 7338%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7339%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7338.
 have N7337:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7337%num (@Emux VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::false;true])(@Eref VarOrder.T 7258%num))(@Eref VarOrder.T 7210%num)(@Eref VarOrder.T 7338%num))ltac:(member).
 have T7337:=proj1 N7337. cbn[LoFirrtl.type_of_fexpr]in T7337. rewrite type_7210 T7338 in T7337.
 have [_ A7337]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7337 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7337. cbn[LoFirrtl.type_of_fexpr]in A7337. rewrite type_7210 T7338 in A7337.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7337. cbn[LoFirrtl.type_of_fexpr]in A7337. rewrite type_7258 Chosen in A7337.
 rewrite ?zext0 in A7337.
 change(Store.acc 7337%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7338%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7337.
 have N7295:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7295%num (@Emux VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::true;true])(@Eref VarOrder.T 7258%num))(@Eref VarOrder.T 7204%num)(@Eref VarOrder.T 7337%num))ltac:(member).
 have T7295:=proj1 N7295. cbn[LoFirrtl.type_of_fexpr]in T7295. rewrite type_7204 T7337 in T7295.
 have [_ A7295]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7295 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7295. cbn[LoFirrtl.type_of_fexpr]in A7295. rewrite type_7204 T7337 in A7295.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7295. cbn[LoFirrtl.type_of_fexpr]in A7295. rewrite type_7258 Chosen in A7295.
 rewrite ?zext0 in A7295.
 change(Store.acc 7295%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7337%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7295.
 have N7285:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7285%num (@Eref VarOrder.T 7295%num)ltac:(member).
 have [_ A7285]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7285 Logic.eq_refl.
 change(Store.acc 7285%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 7295%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 7295%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7285. rewrite T7295 in A7285.
 by rewrite alias_7268 A7285 A7295 A7337 A7338 A7339 alias_7222 alias_270 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem selected_cpu_request :LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false;false] ->is_zero(Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Chosen Active.
 have Fired:Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite(DUTMemoryArbiterCacheStep.DUTMemoryArbiterCacheStep.cache_fire_boolean view)Active.
 have Handshake:=proj1(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.actual_handshake view). rewrite Handshake in Fired.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7257%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 7198%num)(@Eref VarOrder.T 7268%num))ltac:(apply DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.control_equation_pending;cbn[DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.control_equation_statements List.In];tauto).
 have [_ Value]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 7257%num 7198%num 7268%num(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.type_7198 view)type_7268 Node.
 rewrite Value in Fired.
 have Both:lsb(Store.acc 7198%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && lsb(Store.acc 7268%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by injection Fired.
 have /andP[_ Bit]:=Both.
 rewrite(chosen_zero_route Chosen)DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.fit_one DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb in Bit.
 case Zero:(is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Equal:=@is_zero_zeros _ Zero. rewrite Equal lsb_zeros in Bit. discriminate Bit.
Qed.
End Actual.
Print Assumptions chosen_zero_route.
Print Assumptions selected_cpu_request.
End DUTMemoryCPURequestRoute.
