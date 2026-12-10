From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates LoExpressionFacts.
From NutProof Require DUTMemoryBackendCacheResponseBindings DUTMemoryBackendCacheResponse UIntComparisonZero.
Module DUTMemoryBackendCacheReady.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.control_equation_pending; cbn[DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type_7196:TE.vtyp 7196%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_7196.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_7196. Qed.
Lemma type_46:TE.vtyp 46%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_46.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_46. Qed.
Lemma type_45:TE.vtyp 45%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_45.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_45. Qed.
Lemma type_258:TE.vtyp 258%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_258.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_258. Qed.
Lemma type_257:TE.vtyp 257%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_257.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_257. Qed.
Lemma type_94:TE.vtyp 94%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_94.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_94. Qed.
Lemma type_216:TE.vtyp 216%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_216.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_216. Qed.
Lemma type_230:TE.vtyp 230%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_230.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_230. Qed.
Lemma type_244:TE.vtyp 244%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_244.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_244. Qed.
Lemma alias_46:Store.acc 46%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 45%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46%num 45%num 1 ltac:(member) type_46). Qed.
Lemma alias_45:Store.acc 45%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7227%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 45%num 7227%num 1 ltac:(member) type_45). Qed.
Lemma alias_258:Store.acc 258%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 258%num 257%num 1 ltac:(member) type_258). Qed.
Lemma alias_257:Store.acc 257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 94%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 257%num 94%num 1 ltac:(member) type_257). Qed.
Lemma alias_94:Store.acc 94%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 93%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 94%num 93%num 1 ltac:(member) type_94). Qed.
Theorem zero_selected_ready :
 UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 93%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 46%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 intros Selected Ready.
 have Zero:=UIntComparisonZero.UIntComparisonZero.zero_literal_selected _ Selected.
 have Not1:=UIntComparisonZero.UIntComparisonZero.nonzero_literal_excluded [::true] _ Logic.eq_refl Zero.
 have Not2:=UIntComparisonZero.UIntComparisonZero.nonzero_literal_excluded [::false;true] _ Logic.eq_refl Zero.
 have Not3:=UIntComparisonZero.UIntComparisonZero.nonzero_literal_excluded [::true;true] _ Logic.eq_refl Zero.
 have N7271:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7271%num (@Evalidif VarOrder.T (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 7196%num))(@Eref VarOrder.T 258%num))ltac:(member).
 have T7271:=proj1 N7271. change(TE.vtyp 7271%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.vtyp 258%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))in T7271. rewrite type_258 in T7271.
 destruct N7271 as [_ [word [Eval A7271]]].
 cbn[LoFormalExpr.LoFormalExpr.formal_value LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr]in Eval.
 rewrite type_7196 UIntComparisonZero.UIntComparisonZero.unsigned_comparison Selected in Eval.
 change(Some(Store.acc 258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Eval.
 have Equal:=Some_inj Eval. subst word.
 change(Store.acc 7271%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 258%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 258%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7271. rewrite type_258 in A7271.
 have N7270:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7270%num (@Emux VarOrder.T (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 7196%num))(@Eref VarOrder.T 244%num)(@Eref VarOrder.T 7271%num))ltac:(member).
 have T7270:=proj1 N7270. cbn[LoFirrtl.type_of_fexpr]in T7270. rewrite type_244 T7271 in T7270.
 have [_ A7270]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7270 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7270. cbn[LoFirrtl.type_of_fexpr]in A7270. rewrite type_244 T7271 in A7270.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7270. cbn[LoFirrtl.type_of_fexpr]in A7270. rewrite type_7196 in A7270.
 rewrite UIntComparisonZero.UIntComparisonZero.unsigned_comparison ?zext0 ?not_is_zero_singleton in A7270.
 change(Store.acc 7270%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if UIntComparisonZero.UIntComparisonZero.equal_unsigned [::true](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 244%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 7271%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7270.
 have N7269:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7269%num (@Emux VarOrder.T (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::false;true])(@Eref VarOrder.T 7196%num))(@Eref VarOrder.T 230%num)(@Eref VarOrder.T 7270%num))ltac:(member).
 have T7269:=proj1 N7269. cbn[LoFirrtl.type_of_fexpr]in T7269. rewrite type_230 T7270 in T7269.
 have [_ A7269]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7269 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7269. cbn[LoFirrtl.type_of_fexpr]in A7269. rewrite type_230 T7270 in A7269.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7269. cbn[LoFirrtl.type_of_fexpr]in A7269. rewrite type_7196 in A7269.
 rewrite UIntComparisonZero.UIntComparisonZero.unsigned_comparison ?zext0 ?not_is_zero_singleton in A7269.
 change(Store.acc 7269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false;true](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 230%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 7270%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7269.
 have N7242:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7242%num (@Emux VarOrder.T (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::true;true])(@Eref VarOrder.T 7196%num))(@Eref VarOrder.T 216%num)(@Eref VarOrder.T 7269%num))ltac:(member).
 have T7242:=proj1 N7242. cbn[LoFirrtl.type_of_fexpr]in T7242. rewrite type_216 T7269 in T7242.
 have [_ A7242]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7242 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7242. cbn[LoFirrtl.type_of_fexpr]in A7242. rewrite type_216 T7269 in A7242.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7242. cbn[LoFirrtl.type_of_fexpr]in A7242. rewrite type_7196 in A7242.
 rewrite UIntComparisonZero.UIntComparisonZero.unsigned_comparison ?zext0 ?not_is_zero_singleton in A7242.
 change(Store.acc 7242%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if UIntComparisonZero.UIntComparisonZero.equal_unsigned [::true;true](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 216%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 7269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7242.
 have N7227:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7227%num (@Eref VarOrder.T 7242%num)ltac:(member).
 have [_ A7227]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7227 Logic.eq_refl.
 change(Store.acc 7227%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 7242%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 7242%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7227. rewrite T7242 in A7227.
 rewrite alias_46 alias_45 A7227 A7242 Not3 A7269 Not2 A7270 Not1 A7271 alias_258 alias_257 alias_94 Ready. reflexivity.
Qed.
End Actual.
Print Assumptions zero_selected_ready.
End DUTMemoryBackendCacheReady.
