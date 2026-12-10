From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates LoExpressionFacts.
From NutProof Require DUTMemoryBackendCacheResponseBindings UIntComparisonZero.
Module DUTMemoryBackendCacheResponse.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.control_equation_pending; cbn[DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type_1068:TE.vtyp 1068%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_1068.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_1068. Qed.
Lemma type_1067:TE.vtyp 1067%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_1067.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_1067. Qed.
Lemma type_90:TE.vtyp 90%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_90.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_90. Qed.
Lemma type_89:TE.vtyp 89%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_89.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_89. Qed.
Lemma type_212:TE.vtyp 212%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_212.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_212. Qed.
Lemma type_211:TE.vtyp 211%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_211.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_211. Qed.
Lemma type_7196:TE.vtyp 7196%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.initial_7196.
 - exact DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.frame_7196. Qed.
Lemma alias_1068:Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 1067%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1068%num 1067%num 1 ltac:(member) type_1068). Qed.
Lemma alias_1067:Store.acc 1067%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 90%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1067%num 90%num 1 ltac:(member) type_1067). Qed.
Lemma alias_90:Store.acc 90%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 89%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 90%num 89%num 1 ltac:(member) type_90). Qed.
Lemma alias_89:Store.acc 89%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7240%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 89%num 7240%num 1 ltac:(member) type_89). Qed.
Lemma alias_212:Store.acc 212%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 212%num 211%num 1 ltac:(member) type_212). Qed.
Theorem response_formula :
 Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)
 (if UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) then Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view) else [::false]).
Proof.
 have N7272:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7272%num (@Eref VarOrder.T 212%num) ltac:(member).
 have T7272:=proj1 N7272. change(TE.vtyp 7272%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.vtyp 212%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))in T7272. rewrite type_212 in T7272.
 have [_ A7272]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7272 Logic.eq_refl.
 change(Store.acc 7272%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 212%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 212%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7272. rewrite type_212 in A7272.
 have N7240:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7240%num (@Emux VarOrder.T (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 7196%num))(@Eref VarOrder.T 7272%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have [_ A7240]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7240 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7240. cbn[LoFirrtl.type_of_fexpr]in A7240. rewrite T7272 in A7240.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7240.
 cbn[LoFirrtl.type_of_fexpr]in A7240. rewrite type_7196 in A7240.
 rewrite UIntComparisonZero.UIntComparisonZero.unsigned_comparison in A7240.
 rewrite ?zext0 ?not_is_zero_singleton in A7240.
 change(Store.acc 7240%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 7272%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else [::false]))in A7240.
 rewrite alias_1068 alias_1067 alias_90 alias_89 A7240 A7272 alias_212 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 case Selected:(UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
Print Assumptions response_formula.
End DUTMemoryBackendCacheResponse.
