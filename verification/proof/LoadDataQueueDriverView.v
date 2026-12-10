From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require LoadDataQueueDriverBindings LoadDataQueueMemory MemoryQueueEnqueueView ActualBooleanAndFactors BooleanNodeZero.
Module LoadDataQueueDriverView.
Module B:=LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.
Module M:=LoadDataQueueMemory.LoadDataQueueMemory.
Module Q:=MemoryQueueEnqueueView.MemoryQueueEnqueueView.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=unfold B.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=apply B.wire_type;unfold B.wires;cbn[List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)B.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)(L.lane_store view)sink expr.
Proof. move=>Member. exact(V.view_nodes view _ _ (B.member_pending _ Member)). Qed.
Lemma alias sink source width:List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))B.statements ->List.In(sink,Fuint width)B.wires ->
 Store.acc sink(L.lane_store view)=C.fit(Fuint width)(Store.acc source(L.lane_store view)).
Proof. move=>Member TypeMember. exact(L.lane_reference_connection view _ _ _ (B.member_pending _ Member)(B.wire_type choices phase previous inputs states view _ _ TypeMember)). Qed.
Ltac ref_alias:=apply alias;[member|unfold B.wires;cbn[List.In];tauto].
Lemma node_alias sink source width:List.In(@Snode VarOrder.T sink(@Eref VarOrder.T source))B.statements ->TE.vtyp source(V.view_types view)=Fuint width ->
 Store.acc sink(L.lane_store view)=C.fit(Fuint width)(Store.acc source(L.lane_store view)).
Proof. move=>Member SourceType. have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (equation _ _ Member)Logic.eq_refl. cbn[LoFirrtl.type_of_fexpr]in Value. by rewrite SourceType P.value_ref in Value. Qed.
Lemma input_type:TE.vtyp 1791%num(V.view_types view)=Fuint 64.
Proof.
 have[T0 _]:=P.node_legacy choices phase[::]_ _ _ _ (equation 1815%num _ ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0. have T1064:TE.vtyp 1064%num(V.view_types view)=Fuint 64 by typ. rewrite T1064 in T0.
 have[T1 _]:=P.node_legacy choices phase[::]_ _ _ _ (equation 1792%num _ ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T1. rewrite T0 in T1.
 have[T2 _]:=P.node_legacy choices phase[::]_ _ _ _ (equation 1791%num _ ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T2. by rewrite T1 in T2.
Qed.
Lemma input_route:Store.acc 8446%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 1791%num(L.lane_store view)).
Proof.
 have A985:=node_alias 985%num 1791%num 64 ltac:(member)input_type.
 have A986:Store.acc 986%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 985%num(L.lane_store view)) by ref_alias.
 have A7685:Store.acc 7685%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 986%num(L.lane_store view)) by ref_alias.
 have A8445:=node_alias 8445%num 7685%num 64 ltac:(member)ltac:(typ).
 have A8446:Store.acc 8446%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 8445%num(L.lane_store view)) by ref_alias.
 by rewrite A8446 A8445 A7685 A986 A985 !P.fit_idempotent.
Qed.
Theorem accepted_input_active:
 Store.acc 9358%num(L.lane_store view)=[::true] ->is_zero(Store.acc 8452%num(L.lane_store view))=false.
Proof.
 move=>Fire. case Zero:(is_zero(Store.acc 8452%num(L.lane_store view)));last reflexivity.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (equation 8837%num _ ltac:(member))Logic.eq_refl.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite !P.value_ref Zero !P.value_literal !subnn !zext0 in Value.
 change(Store.acc 8837%num(L.lane_store view)=[::false])in Value.
 have A8838:Store.acc 8838%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 8837%num(L.lane_store view)) by ref_alias.
 have A9294:Store.acc 9294%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 8838%num(L.lane_store view)) by ref_alias.
 have Off:Store.acc 9294%num(L.lane_store view)=[::false] by rewrite A9294 A8838 Value.
 have TL:TE.vtyp 9302%num(V.view_types view)=Fuint 1 by typ.
 have TR:TE.vtyp 9294%num(V.view_types view)=Fuint 1 by typ.
 have N:=equation 9366%num _ ltac:(member).
 have BandOff:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](V.view_types view)(L.lane_store view)9366%num 9302%num 9294%num TL TR(or_intror Off)N.
 have[TB _]:=P.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TB. rewrite TL TR in TB.
 have A9358:=node_alias 9358%num 9366%num 1 ltac:(member)TB.
 rewrite A9358 BandOff in Fire. discriminate Fire.
Qed.
Theorem accepted_payload:
 Store.acc 9358%num(L.lane_store view)=[::true] ->
 Store.acc 9292%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 1791%num(L.lane_store view)).
Proof.
 move=>Fire. have Active:=accepted_input_active Fire.
 have[TR _]:=P.node_legacy choices phase[::]_ _ _ _ (equation 9142%num _ ltac:(member))Logic.eq_refl.
 change(TE.vtyp 9142%num(V.view_types view)=Fuint 64)in TR.
 have TL:TE.vtyp 8446%num(V.view_types view)=Fuint 64 by typ.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (equation 8833%num _ ltac:(member))Logic.eq_refl.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TL TR !P.value_ref Active in Value.
 cbn[Nat.max Nat.sub]in Value.
 rewrite ?zext0 in Value.
 change(Store.acc 8833%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 8446%num(L.lane_store view)))in Value.
 have A8834:Store.acc 8834%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 8833%num(L.lane_store view)) by ref_alias.
 have A9292:Store.acc 9292%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 8834%num(L.lane_store view)) by ref_alias.
 by rewrite A9292 A8834 Value input_route !P.fit_idempotent.
Qed.
Lemma validif_data:
 Store.acc 9358%num(L.lane_store view)=[::true] ->Store.acc 9324%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 9292%num(L.lane_store view)).
Proof.
 move=>Gate. have[_[word[Eval Sink]]]:=equation 9324%num _ ltac:(member).
 cbn[F.formal_value F.formal_value_at]in Eval. rewrite Gate in Eval. inversion Eval;subst word.
 cbn[LoFirrtl.type_of_fexpr]in Sink. have T:TE.vtyp 9292%num(V.view_types view)=Fuint 64 by typ. by rewrite T in Sink.
Qed.
Theorem enqueue_ports e E:
 Store.acc 9309%num(L.lane_store view)=[::e] ->Store.acc 9358%num(L.lane_store view)=[::E] ->
 Store.acc 9327%num(L.lane_store view)=[::E] /\
 (E=true ->Store.acc 9323%num(L.lane_store view)=[::true] /\Store.acc 9328%num(L.lane_store view)=[::e] /\
 Store.acc 9325%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 9292%num(L.lane_store view))).
Proof.
 move=>Ptr Fire.
 have EN:=Q.enable_mux view 9316%num 9358%num E ltac:(unfold MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements;cbn[List.In];tauto)Fire.
 have EC:Store.acc 9327%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 9316%num(L.lane_store view)) by ref_alias.
 split;first by rewrite EC EN;destruct E.
 move=>Active. subst E.
 have AN:=Q.validif_ref view 9318%num 9358%num 9309%num 1 ltac:(unfold MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements;cbn[List.In];tauto)ltac:(apply MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.wire_type;unfold MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.wires;cbn[List.In];tauto)Fire.
 have MN:=Q.validif_mask view 9310%num 9358%num ltac:(unfold MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements;cbn[List.In];tauto)Fire.
 have DN:=validif_data Fire.
 have MASK:Store.acc 9323%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 9310%num(L.lane_store view)) by ref_alias.
 have ADDR:Store.acc 9328%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 9318%num(L.lane_store view)) by ref_alias.
 have DATA:Store.acc 9325%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 9324%num(L.lane_store view)) by ref_alias.
 split;first by rewrite MASK MN. split;first by rewrite ADDR AN Ptr;destruct e.
 by rewrite DATA DN P.fit_idempotent.
Qed.
Theorem output_alias:Store.acc 9132%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 9344%num(L.lane_store view)).
Proof.
 have A9298:Store.acc 9298%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 9344%num(L.lane_store view)) by ref_alias.
 have A9132:Store.acc 9132%num(L.lane_store view)=C.fit(Fuint 64)(Store.acc 9298%num(L.lane_store view)) by ref_alias.
 by rewrite A9132 A9298 P.fit_idempotent.
Qed.
Theorem reader_enabled:Store.acc 9330%num(L.lane_store view)=[::true].
Proof.
 have Member:List.In(@Sfcnct VarOrder.T 9330%num(@Econst VarOrder.T(Fuint 1)[::true]))(C.pending lo_module_0_stmts).
 { apply B.member_pending;cbn[B.statements List.In];tauto. }
 have Typ:TE.vtyp 9330%num(V.view_types view)=Fuint 1 by typ.
 have[word[Value Sink]]:=V.view_connections view _ _ Member.
 change(Some[::true]=Some word)in Value.
 injection Value as Same. subst word.
 by rewrite Typ in Sink.
Qed.
Theorem reader_address:Store.acc 9331%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 9307%num(L.lane_store view)).
Proof. ref_alias. Qed.
End Actual.
End LoadDataQueueDriverView.
