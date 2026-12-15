From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require LoadDataQueueDriverBindings LoadDataQueueMemory MemoryQueueEnqueueView ActualBooleanAndFactors BooleanNodeZero.
Module LoadDataQueueDriverView.








Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=apply NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.wire_type;unfold NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.wires;cbn[List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink expr.
Proof. move=>Member. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.member_pending _ Member)). Qed.
Lemma alias sink source width:List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.statements ->List.In(sink,Fuint width)NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.wires ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Member TypeMember. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view _ _ _ (NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.member_pending _ Member)(NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.wire_type choices phase previous inputs states view _ _ TypeMember)). Qed.
Ltac ref_alias:=apply alias;[member|unfold NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.wires;cbn[List.In];tauto].
Lemma node_alias sink source width:List.In(@Snode VarOrder.T sink(@Eref VarOrder.T source))NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.statements ->TE.vtyp source(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Member SourceType. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation _ _ Member)Logic.eq_refl. cbn[LoFirrtl.type_of_fexpr]in Value. by rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. Qed.
Lemma input_type:TE.vtyp 1791%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 have[T0 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation 1815%num _ ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0. have T1064:TE.vtyp 1064%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ. rewrite T1064 in T0.
 have[T1 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation 1792%num _ ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T1. rewrite T0 in T1.
 have[T2 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation 1791%num _ ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T2. by rewrite T1 in T2.
Qed.
Lemma input_route:Store.acc 8446%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1791%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have A985:=node_alias 985%num 1791%num 64 ltac:(member)input_type.
 have A986:Store.acc 986%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 985%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 have A7685:Store.acc 7685%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 986%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 have A8445:=node_alias 8445%num 7685%num 64 ltac:(member)ltac:(typ).
 have A8446:Store.acc 8446%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8445%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 by rewrite A8446 A8445 A7685 A986 A985 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem accepted_input_active:
 Store.acc 9358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->is_zero(Store.acc 8452%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Fire. case Zero:(is_zero(Store.acc 8452%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation 8837%num _ ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Zero !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !subnn !zext0 in Value.
 change(Store.acc 8837%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Value.
 have A8838:Store.acc 8838%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8837%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 have A9294:Store.acc 9294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8838%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 have Off:Store.acc 9294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite A9294 A8838 Value.
 have TL:TE.vtyp 9302%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have TR:TE.vtyp 9294%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have N:=equation 9366%num _ ltac:(member).
 have BandOff:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)9366%num 9302%num 9294%num TL TR(or_intror Off)N.
 have[TB _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TB. rewrite TL TR in TB.
 have A9358:=node_alias 9358%num 9366%num 1 ltac:(member)TB.
 rewrite A9358 BandOff in Fire. discriminate Fire.
Qed.
Theorem accepted_payload:
 Store.acc 9358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 9292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1791%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Fire. have Active:=accepted_input_active Fire.
 have[TR _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation 9142%num _ ltac:(member))Logic.eq_refl.
 change(TE.vtyp 9142%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in TR.
 have TL:TE.vtyp 8446%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation 8833%num _ ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TL TR !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Active in Value.
 cbn[Nat.max Nat.sub]in Value.
 rewrite ?zext0 in Value.
 change(Store.acc 8833%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8446%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value.
 have A8834:Store.acc 8834%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8833%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 have A9292:Store.acc 9292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8834%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 by rewrite A9292 A8834 Value input_route !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma validif_data:
 Store.acc 9358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 9324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Gate. have[_[word[Eval Sink]]]:=equation 9324%num _ ltac:(member).
 cbn[firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at]in Eval. rewrite Gate in Eval. inversion Eval;subst word.
 cbn[LoFirrtl.type_of_fexpr]in Sink. have T:TE.vtyp 9292%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ. by rewrite T in Sink.
Qed.
Theorem enqueue_ports e E:
 Store.acc 9309%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::e] ->Store.acc 9358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::E] ->
 Store.acc 9327%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::E] /\
 (E=true ->Store.acc 9323%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 9328%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::e] /\
 Store.acc 9325%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Ptr Fire.
 have EN:=NutProof.MemoryQueueEnqueueView.MemoryQueueEnqueueView.enable_mux view 9316%num 9358%num E ltac:(unfold MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements;cbn[List.In];tauto)Fire.
 have EC:Store.acc 9327%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 9316%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 split;first by rewrite EC EN;destruct E.
 move=>Active. subst E.
 have AN:=NutProof.MemoryQueueEnqueueView.MemoryQueueEnqueueView.validif_ref view 9318%num 9358%num 9309%num 1 ltac:(unfold MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements;cbn[List.In];tauto)ltac:(apply MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.wire_type;unfold MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.wires;cbn[List.In];tauto)Fire.
 have MN:=NutProof.MemoryQueueEnqueueView.MemoryQueueEnqueueView.validif_mask view 9310%num 9358%num ltac:(unfold MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements;cbn[List.In];tauto)Fire.
 have DN:=validif_data Fire.
 have MASK:Store.acc 9323%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 9310%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 have ADDR:Store.acc 9328%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 9318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 have DATA:Store.acc 9325%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 split;first by rewrite MASK MN. split;first by rewrite ADDR AN Ptr;destruct e.
 by rewrite DATA DN NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem output_alias:Store.acc 9132%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have A9298:Store.acc 9298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 have A9132:Store.acc 9132%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by ref_alias.
 by rewrite A9132 A9298 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem reader_enabled:Store.acc 9330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 have Member:List.In(@Sfcnct VarOrder.T 9330%num(@Econst VarOrder.T(Fuint 1)[::true]))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.member_pending;cbn[NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.statements List.In];tauto. }
 have Typ:TE.vtyp 9330%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have[word[Value Sink]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view _ _ Member.
 change(Some[::true]=Some word)in Value.
 injection Value as Same. subst word.
 by rewrite Typ in Sink.
Qed.
Theorem reader_address:Store.acc 9331%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 9307%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. ref_alias. Qed.
End Actual.
End LoadDataQueueDriverView.
