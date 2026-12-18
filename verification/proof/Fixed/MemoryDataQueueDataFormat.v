From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutProof Require Import TypeFlowCertificates ValueFlowCertificates ImmediatePayloadNodeSemantics.
From NutFixed Require Import MemoryDataQueueDataBindings.
Module DUTMemoryReportDataZeroSelected.
Lemma filtered_forall (A:Type)(P:A->Prop)(test:A->bool) xs:
 List.Forall P xs ->List.Forall P(List.filter test xs).
Proof.
 move=> Facts. induction Facts as[|x xs Head Facts IH].
 - constructor.
 - cbn[List.filter]. destruct(test x).
   + constructor;[exact Head|exact IH].
   + exact IH.
Qed.
End DUTMemoryReportDataZeroSelected.
Module DUTMemoryStoreDoubleDataFacts.
Lemma extract64 word:extract 63 0 word=low 64 word.
Proof. unfold extract. change(high 64(low 64 word)=low 64 word). rewrite -{1}(size_low 64 word). exact(high_size _). Qed.
Lemma extract_fit64 word:extract 63 0(LoCircuit.LoCircuit.fit(Fuint 64)word)=LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof. rewrite extract64 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:64<=64)). reflexivity. Qed.
Lemma or_zero_fit word:orB(zeros 64)(LoCircuit.LoCircuit.fit(Fuint 64)word)=LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof. have Width:size(LoCircuit.LoCircuit.fit(Fuint 64)word)=64 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Z:=or0B(LoCircuit.LoCircuit.fit(Fuint 64)word). rewrite Width in Z. exact Z. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equation sink body:List.In(@Snode VarOrder.T sink body)DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)sink body.
Proof. move=>Member. exact(proj1(List.Forall_forall _ _)(DUTMemoryReportDataZeroOpaqueBindings.equations view)_ Member). Qed.
Lemma reference sink source:
 TE.vtyp source(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 List.In(@Snode VarOrder.T sink(@Eref VarOrder.T source))DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc source(ActualRegisterLane.lane_store view)).
Proof.
 move=>Typ Member. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
Lemma mux_refs sink guard lhs rhs:
 TE.vtyp lhs(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 TE.vtyp rhs(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 Store.acc guard(ActualRegisterLane.lane_store view)=[::true] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)))DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc lhs(ActualRegisterLane.lane_store view)).
Proof.
 move=>LT RT Guard Member. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 in Value;try (cbn[LoFirrtl.type_of_fexpr];assumption).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard in Value. exact Value.
Qed.
Lemma mux_literal sink guard lhs flag:
 TE.vtyp lhs(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 Store.acc guard(ActualRegisterLane.lane_store view)=[::flag] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Econst VarOrder.T(Fuint 1)[::false])))DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 Store.acc sink(ActualRegisterLane.lane_store view)=if flag then LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc lhs(ActualRegisterLane.lane_store view))else zeros 64.
Proof.
 move=>LT Guard Member. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Guard in Value.
 destruct flag.
 - change(Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 0(Store.acc lhs(ActualRegisterLane.lane_store view))))in Value. rewrite zext0 in Value. exact Value.
 - exact Value.
Qed.
Lemma or_value sink lhs rhs:
 TE.vtyp lhs(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 TE.vtyp rhs(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)))DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(orB(Store.acc lhs(ActualRegisterLane.lane_store view))(Store.acc rhs(ActualRegisterLane.lane_store view))).
Proof.
 move=>LT RT Member. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(orB(zext 0(Store.acc lhs(ActualRegisterLane.lane_store view)))(zext 0(Store.acc rhs(ActualRegisterLane.lane_store view)))))in Value.
 rewrite !zext0 in Value. exact Value.
Qed.
End Actual.
End DUTMemoryStoreDoubleDataFacts.
Module DUTMemoryStoreDoubleDataTypes.
Definition targets64:seq VarOrder.T:=[::80671%num;80669%num;80667%num;80665%num;80664%num;80662%num;80660%num;80663%num;80661%num;80477%num].
Lemma certificate:check_type_targets targets64(Fuint 64)(propagate_node_types DUTMemoryReportDataZeroOpaqueBindings.type_nodes(frontier_type_table DUTMemoryReportDataZeroOpaqueBindings.type_frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env propagate_node_types frontier_type_table.
Theorem node64 {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member.
 apply(checked_type_targets_sound DUTMemoryReportDataZeroOpaqueBindings.type_frontier DUTMemoryReportDataZeroOpaqueBindings.type_nodes targets64(Fuint 64)(ActualFlatEdgeView.view_types view)).
 - unfold frontier_type_facts,DUTMemoryReportDataZeroOpaqueBindings.type_frontier.
   repeat(apply List.Forall_cons;[apply DUTMemoryReportDataZeroOpaqueBindings.declared_field_type;cbn[DUTMemoryReportDataZeroOpaqueBindings.declared_fields List.In];tauto|]);constructor.
 - apply(formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
   apply List.Forall_forall. move=> st SM.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTMemoryReportDataZeroOpaqueBindings.type_tags SM.
   have Pending:=DUTMemoryReportDataZeroOpaqueBindings.type_member st SM.
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.view_nodes view _ _ Pending).
 - exact certificate.
 - exact Member.
Qed.
Print Assumptions node64.
End DUTMemoryStoreDoubleDataTypes.
Module DUTMemoryStoreFormatControl.
Definition targets(a b:bool):seq(VarOrder.T*bits):=[::(80126%num,[::true]);(80672%num,[::~~a && ~~b]);(80670%num,[::a && ~~b]);(80668%num,[::~~a && b]);(80666%num,[::a && b])].
Definition frontier(a b:bool):seq(VarOrder.T*(fgtyp*bits)):=[::(80153%num,(Fuint 3,zeros 3));(80468%num,(Fuint 2,[::a;b]))].
Definition nodes:=List.filter(fun st:LoCircuit.LoCircuit.stmt=>match st with Snode id _=>has(fun kv=>id==kv.1)(targets false false)|_=>false end)DUTMemoryReportDataZeroOpaqueBindings.nodes.
Lemma certificate a b:all(fun kv=>ValueFlowCertificates.ValueFlowCertificates.check_value_target kv.1 kv.2(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier a b)nodes))(targets a b)=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view))nodes.
Proof. unfold nodes. exact(DUTMemoryReportDataZeroSelected.filtered_forall _ _ _ _(DUTMemoryReportDataZeroOpaqueBindings.equations view)). Qed.
Lemma frontiers a b:
 Store.acc 80153%num(ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 80468%num(ActualRegisterLane.lane_store view)=[::a;b] ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier a b).
Proof.
 move=> Idle Size. unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
 constructor;first exact(conj(DUTMemoryReportDataZeroOpaqueBindings.field_type view 80153%num(Fuint 3)ltac:(cbn[DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto))Idle).
 constructor;first exact(conj(DUTMemoryReportDataZeroOpaqueBindings.field_type view 80468%num(Fuint 2)ltac:(cbn[DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto))Size).
 constructor.
Qed.
Local Opaque nodes frontier ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowCertificates.ValueFlowCertificates.check_value_target.
Theorem guard_value a b id word:
 Store.acc 80153%num(ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 80468%num(ActualRegisterLane.lane_store view)=[::a;b] ->
 List.In(id,word)(targets a b) ->Store.acc id(ActualRegisterLane.lane_store view)=word.
Proof.
 move=> Idle Size Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate a b)Member.
 exact(ValueFlowCertificates.ValueFlowCertificates.checked_value_target_sound (frontier a b)nodes id word choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontiers a b Idle Size)equations Check).
Qed.
End Actual.
Print Assumptions guard_value.
End DUTMemoryStoreFormatControl.
Module DUTMemoryStoreFormatData.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Ltac ft:=apply DUTMemoryReportDataZeroOpaqueBindings.field_type;cbn[DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto.
Ltac nt:=apply DUTMemoryStoreDoubleDataTypes.node64;cbn[DUTMemoryStoreDoubleDataTypes.targets64 List.In];tauto.
Ltac nm:=cbn[DUTMemoryReportDataZeroOpaqueBindings.nodes List.In];tauto.
Ltac gm:=cbn[DUTMemoryStoreFormatControl.targets List.In];tauto.
Lemma repeat_node {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width word:
 TE.vtyp source(ActualFlatEdgeView.view_types view)=Fuint width ->
 Store.acc source(ActualRegisterLane.lane_store view)=word ->size word=width ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T source)(@Eref VarOrder.T source)))DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 TE.vtyp sink(ActualFlatEdgeView.view_types view)=Fuint(width+width) /\
 Store.acc sink(ActualRegisterLane.lane_store view)=cat word word.
Proof.
 move=>Typed Value Width Member.
 have Ref:LoCircuit.LoCircuit.value(@Eref VarOrder.T source)(ActualRegisterLane.lane_store view)(ActualFlatEdgeView.view_types view)=word by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value.
 exact(ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)sink(@Eref VarOrder.T source)(@Eref VarOrder.T source)width width word word(erefl true)(erefl true)Typed Typed Ref Ref Width Width(DUTMemoryStoreDoubleDataFacts.equation view sink _ Member)).
Qed.

Definition repeat2(word:bits):=cat word word.
Definition repeat4(word:bits):=repeat2(repeat2 word).
Definition repeat8(word:bits):=repeat2(repeat4 word).
Definition format(a b:bool)(word:bits):bits:=
 LoCircuit.LoCircuit.fit(Fuint 64)(orB
 (LoCircuit.LoCircuit.fit(Fuint 64)(orB
 (LoCircuit.LoCircuit.fit(Fuint 64)(orB
 (if ~~a && ~~b then LoCircuit.LoCircuit.fit(Fuint 64)(repeat8(extract 7 0 word))else zeros 64)
 (if a && ~~b then LoCircuit.LoCircuit.fit(Fuint 64)(repeat4(extract 15 0 word))else zeros 64)))
 (if ~~a && b then LoCircuit.LoCircuit.fit(Fuint 64)(repeat2(extract 31 0 word))else zeros 64)))
 (if a && b then LoCircuit.LoCircuit.fit(Fuint 64)word else zeros 64)).
Theorem idle_format_data {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)a b:
 Store.acc 80153%num(ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 80468%num(ActualRegisterLane.lane_store view)=[::a;b] ->
 Store.acc 95%num(ActualRegisterLane.lane_store view)=format a b(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7572%num(ActualRegisterLane.lane_store view))).
Proof.
 move=> Idle Size.
 have G44911:=DUTMemoryStoreFormatControl.guard_value view a b 80126%num[::true]Idle Size ltac:(gm).
 have G45457:=DUTMemoryStoreFormatControl.guard_value view a b 80672%num[::~~a && ~~b]Idle Size ltac:(gm).
 have G45455:=DUTMemoryStoreFormatControl.guard_value view a b 80670%num[::a && ~~b]Idle Size ltac:(gm).
 have G45453:=DUTMemoryStoreFormatControl.guard_value view a b 80668%num[::~~a && b]Idle Size ltac:(gm).
 have G45451:=DUTMemoryStoreFormatControl.guard_value view a b 80666%num[::a && b]Idle Size ltac:(gm).
 have V7955:=DUTMemoryStoreDoubleDataFacts.reference view 8355%num 7572%num ltac:(ft)ltac:(nm).
 have[_ V41413]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)75911%num 8355%num 63 0(DUTMemoryStoreDoubleDataFacts.equation view 75911%num _ ltac:(nm)).
 rewrite V7955 DUTMemoryStoreDoubleDataFacts.extract_fit64 in V41413.
 have V41567:=DUTMemoryStoreDoubleDataFacts.reference view 76065%num 75911%num ltac:(ft)ltac:(nm).
 have V44949:=DUTMemoryStoreDoubleDataFacts.mux_refs view 80164%num 80126%num 76065%num 80238%num ltac:(ft)ltac:(ft)G44911 ltac:(nm).
 have V44950:=DUTMemoryStoreDoubleDataFacts.reference view 80165%num 80164%num ltac:(ft)ltac:(nm).
 have[T80666 V45463]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)80678%num 80165%num 7 0(DUTMemoryStoreDoubleDataFacts.equation view 80678%num _ ltac:(nm)).
 have W45463:size(extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view)))= 8:=size_extract 7 0 _.
 have[T80663 V45460]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)80675%num 80165%num 15 0(DUTMemoryStoreDoubleDataFacts.equation view 80675%num _ ltac:(nm)).
 have W45460:size(extract 15 0(Store.acc 80165%num(ActualRegisterLane.lane_store view)))= 16:=size_extract 15 0 _.
 have[T80661 V45458]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)80673%num 80165%num 31 0(DUTMemoryStoreDoubleDataFacts.equation view 80673%num _ ltac:(nm)).
 have W45458:size(extract 31 0(Store.acc 80165%num(ActualRegisterLane.lane_store view)))= 32:=size_extract 31 0 _.
 have[T80665 V45462]:=repeat_node view 80677%num 80678%num 8 (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) T80666 V45463 W45463 ltac:(nm).
 have W45462:size(cat (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))))= 16 by rewrite size_cat W45463;reflexivity.
 have[T80664 V45461]:=repeat_node view 80676%num 80677%num 16 _ T80665 V45462 W45462 ltac:(nm).
 have W45461:size(cat (cat (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view)))) (cat (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view)))))= 32 by rewrite size_cat W45462;reflexivity.
 have[T80659 V45456]:=repeat_node view 80671%num 80676%num 32 _ T80664 V45461 W45461 ltac:(nm).
 have W45456:size(cat (cat (cat (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view)))) (cat (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))))) (cat (cat (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view)))) (cat (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))))))= 64 by rewrite size_cat W45461;reflexivity.
 have[T80662 V45459]:=repeat_node view 80674%num 80675%num 16 (extract 15 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) T80663 V45460 W45460 ltac:(nm).
 have W45459:size(cat (extract 15 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) (extract 15 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))))= 32 by rewrite size_cat W45460;reflexivity.
 have[T80657 V45454]:=repeat_node view 80669%num 80674%num 32 _ T80662 V45459 W45459 ltac:(nm).
 have W45454:size(cat (cat (extract 15 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) (extract 15 0(Store.acc 80165%num(ActualRegisterLane.lane_store view)))) (cat (extract 15 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) (extract 15 0(Store.acc 80165%num(ActualRegisterLane.lane_store view)))))= 64 by rewrite size_cat W45459;reflexivity.
 have[T80655 V45452]:=repeat_node view 80667%num 80673%num 32 (extract 31 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) T80661 V45458 W45458 ltac:(nm).
 have W45452:size(cat (extract 31 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))) (extract 31 0(Store.acc 80165%num(ActualRegisterLane.lane_store view))))= 64 by rewrite size_cat W45458;reflexivity.
 have V45450:=DUTMemoryStoreDoubleDataFacts.mux_literal view 80665%num 80672%num 80671%num (~~a && ~~b) ltac:(nt)G45457 ltac:(nm).
 have V45449:=DUTMemoryStoreDoubleDataFacts.mux_literal view 80664%num 80670%num 80669%num (a && ~~b) ltac:(nt)G45455 ltac:(nm).
 have V45447:=DUTMemoryStoreDoubleDataFacts.mux_literal view 80662%num 80668%num 80667%num (~~a && b) ltac:(nt)G45453 ltac:(nm).
 have V45445:=DUTMemoryStoreDoubleDataFacts.mux_literal view 80660%num 80666%num 80165%num (a && b) ltac:(ft)G45451 ltac:(nm).
 have V45448:=DUTMemoryStoreDoubleDataFacts.or_value view 80663%num 80665%num 80664%num ltac:(nt)ltac:(nt)ltac:(nm).
 have V45446:=DUTMemoryStoreDoubleDataFacts.or_value view 80661%num 80663%num 80662%num ltac:(nt)ltac:(nt)ltac:(nm).
 have V45262:=DUTMemoryStoreDoubleDataFacts.or_value view 80477%num 80661%num 80660%num ltac:(nt)ltac:(nt)ltac:(nm).
 have V45250:=DUTMemoryStoreDoubleDataFacts.reference view 80465%num 80477%num ltac:(nt)ltac:(nm).
 have V44976:=DUTMemoryStoreDoubleDataFacts.reference view 80191%num 80465%num ltac:(ft)ltac:(nm).
 have V41686:=DUTMemoryStoreDoubleDataFacts.reference view 76384%num 80191%num ltac:(ft)ltac:(nm).
 have V8169:=DUTMemoryStoreDoubleDataFacts.reference view 8569%num 76384%num ltac:(ft)ltac:(nm).
 have V95:=DUTMemoryStoreDoubleDataFacts.reference view 95%num 8569%num ltac:(ft)ltac:(nm).
 rewrite V95 V8169 V41686 V44976 V45250 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent V45262 V45446 V45448 V45450 V45449 V45447 V45445 V45456 V45454 V45452 V44950 V44949 V41567 V41413 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite /format /repeat8 /repeat4 /repeat2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions idle_format_data.
End DUTMemoryStoreFormatData.
Module MemoryStoreFormatProjection.


Definition selected(a b:bool)word:=
 if b then(if a then LoCircuit.LoCircuit.fit(Fuint 64)word else LoCircuit.LoCircuit.fit(Fuint 64)(DUTMemoryStoreFormatData.repeat2(extract 31 0 word)))
 else(if a then LoCircuit.LoCircuit.fit(Fuint 64)(DUTMemoryStoreFormatData.repeat4(extract 15 0 word))else LoCircuit.LoCircuit.fit(Fuint 64)(DUTMemoryStoreFormatData.repeat8(extract 7 0 word))).
Lemma right_zero word:orB(LoCircuit.LoCircuit.fit(Fuint 64)word)(zeros 64)=LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof. have W:size(LoCircuit.LoCircuit.fit(Fuint 64)word)=64 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. have Z:=orB0(LoCircuit.LoCircuit.fit(Fuint 64)word). rewrite W in Z. exact Z. Qed.
Lemma format_selected a b word:DUTMemoryStoreFormatData.format a b word=selected a b word.
Proof.
 destruct a,b;rewrite /DUTMemoryStoreFormatData.format /selected;cbn [negb andb];
 repeat first[rewrite DUTMemoryStoreDoubleDataFacts.or_zero_fit|rewrite right_zero|rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent];reflexivity.
Qed.

Lemma extract_low hi word:extract hi 0 word=low(hi+1)word.
Proof. unfold extract. rewrite subn0. rewrite -{1}(size_low(hi+1)word). exact(high_size _). Qed.
Lemma repeat2_low n word:size word=n ->low n(DUTMemoryStoreFormatData.repeat2 word)=word.
Proof. move=>Width. exact(@low_size_cat n word word Width). Qed.
Lemma repeat4_low n word:size word=n ->low n(DUTMemoryStoreFormatData.repeat4 word)=word.
Proof. move=>Width. rewrite /DUTMemoryStoreFormatData.repeat4 /DUTMemoryStoreFormatData.repeat2 -!catA. exact(@low_size_cat n word _ Width). Qed.
Lemma repeat8_low n word:size word=n ->low n(DUTMemoryStoreFormatData.repeat8 word)=word.
Proof. move=>Width. rewrite /DUTMemoryStoreFormatData.repeat8 /DUTMemoryStoreFormatData.repeat4 /DUTMemoryStoreFormatData.repeat2 -!catA. exact(@low_size_cat n word _ Width). Qed.
Definition width(a b:bool):nat:=if b then(if a then 64 else 32)else(if a then 16 else 8).
Theorem low_format a b word:low(width a b)(DUTMemoryStoreFormatData.format a b word)=low(width a b)word.
Proof.
 rewrite format_selected. destruct a,b;cbn [width selected].
 - by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 64)).
 - rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:16<=64))(repeat4_low 16 _ (size_extract 15 0 _))extract_low. reflexivity.
 - rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))(repeat2_low 32 _ (size_extract 31 0 _))extract_low. reflexivity.
 - rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:8<=64))(repeat8_low 8 _ (size_extract 7 0 _))extract_low. reflexivity.
Qed.
Print Assumptions low_format.
Theorem idle_low_data {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)a b:
 Store.acc 80153%num(ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 80468%num(ActualRegisterLane.lane_store view)=[::a;b] ->
 low(width a b)(Store.acc 95%num(ActualRegisterLane.lane_store view))=
 low(width a b)(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7572%num(ActualRegisterLane.lane_store view))).
Proof. move=>Idle Size. by rewrite(DUTMemoryStoreFormatData.idle_format_data view a b Idle Size)low_format. Qed.
Print Assumptions idle_low_data.
End MemoryStoreFormatProjection.
