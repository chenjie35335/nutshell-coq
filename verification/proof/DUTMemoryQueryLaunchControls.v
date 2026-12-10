From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryQueryLaunchBindings DUTMemoryArbiterHandshake DUTMemoryRequestPipelineControlTypes MemoryQueueStateCarry.
Module DUTMemoryQueryLaunchControls.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.wire_type;cbn[DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.wires List.In];tauto.
Let T106:TE.vtyp 106%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3713:TE.vtyp 3713%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T92:TE.vtyp 92%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T105:TE.vtyp 105%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T8174:TE.vtyp 8174%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T41691:TE.vtyp 41691%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T44981:TE.vtyp 44981%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T1069:TE.vtyp 1069%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T1070:TE.vtyp 1070%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T7949:TE.vtyp 7949%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T41565:TE.vtyp 41565%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T44947:TE.vtyp 44947%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T1778:TE.vtyp 1778%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T998:TE.vtyp 998%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T7929:TE.vtyp 7929%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T41557:TE.vtyp 41557%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T44942:TE.vtyp 44942%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let N3729:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3729%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3730%num)) (@Eref VarOrder.T (3626%num))))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 0(erefl true)).
Let N3730:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3730%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (106%num)) (@Eref VarOrder.T (3713%num))))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 1(erefl true)).
Let N3626:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3626%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3733%num)) (@Eref VarOrder.T (3732%num))))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 2(erefl true)).
Let N3707:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3707%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3626%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 3(erefl true)).
Let N3657:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3657%num ((@Emux VarOrder.T (@Eref VarOrder.T (3707%num)) (@Eref VarOrder.T (92%num)) (@Eref VarOrder.T (3713%num))))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 4(erefl true)).
Let N997:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 997%num ((@Eref VarOrder.T (1778%num)))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 15(erefl true)).
Let N45516:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45516%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44947%num)) (@Eref VarOrder.T (44981%num))))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 20(erefl true)).
Let N45474:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45474%num ((@Eref VarOrder.T (44942%num)))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 21(erefl true)).
Let N45515:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45515%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45516%num)) (@Eref VarOrder.T (45474%num))))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 22(erefl true)).
Let N45514:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45514%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44947%num)) (@Eref VarOrder.T (44981%num))))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 23(erefl true)).
Let N45513:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45513%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45474%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 24(erefl true)).
Let N45512:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45512%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45514%num)) (@Eref VarOrder.T (45513%num))))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 25(erefl true)).
Lemma A106:Store.acc 106%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 106%num 105%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 5(erefl true))T106). Qed.
Lemma A105:Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8174%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 105%num 8174%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 6(erefl true))T105). Qed.
Lemma A8174:Store.acc 8174%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 41691%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8174%num 41691%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 7(erefl true))T8174). Qed.
Lemma A41691:Store.acc 41691%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44981%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41691%num 44981%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 8(erefl true))T41691). Qed.
Lemma A1069:Store.acc 1069%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3657%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1069%num 3657%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 9(erefl true))T1069). Qed.
Lemma A1070:Store.acc 1070%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 1069%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1070%num 1069%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 10(erefl true))T1070). Qed.
Lemma A7949:Store.acc 7949%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 1070%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7949%num 1070%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 11(erefl true))T7949). Qed.
Lemma A41565:Store.acc 41565%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7949%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41565%num 7949%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 12(erefl true))T41565). Qed.
Lemma A44947:Store.acc 44947%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 41565%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44947%num 41565%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 13(erefl true))T44947). Qed.
Lemma A1778:Store.acc 1778%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1778%num 3626%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 14(erefl true))T1778). Qed.
Lemma A998:Store.acc 998%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 997%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 998%num 997%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 16(erefl true))T998). Qed.
Lemma A7929:Store.acc 7929%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 998%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7929%num 998%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 17(erefl true))T7929). Qed.
Lemma A41557:Store.acc 41557%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7929%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41557%num 7929%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 18(erefl true))T41557). Qed.
Lemma A44942:Store.acc 44942%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 41557%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44942%num 41557%num 1(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 19(erefl true))T44942). Qed.
Let T3626:TE.vtyp 3626%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.node_type;cbn[DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.targets List.In];tauto. Qed.
Let T3730:TE.vtyp 3730%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(proj1(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3730%num 106%num 3713%num T106 T3713 N3730)). Qed.
Let T997:TE.vtyp 997%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N997. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T1778 in Ty. exact Ty. Qed.
Let T45474:TE.vtyp 45474%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N45474. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T44942 in Ty. exact Ty. Qed.
Let T45516:TE.vtyp 45516%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(proj1(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 45516%num 44947%num 44981%num T44947 T44981 N45516)). Qed.
Let T45514:TE.vtyp 45514%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(proj1(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 45514%num 44947%num 44981%num T44947 T44981 N45514)). Qed.
Let T45513:TE.vtyp 45513%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(proj1 N45513). Qed.
Lemma A997:Store.acc 997%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 1778%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)997%num _ N997(erefl true). rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. by rewrite T1778 in Value. Qed.
Lemma A45474:Store.acc 45474%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44942%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45474%num _ N45474(erefl true). rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. by rewrite T44942 in Value. Qed.
Theorem capture_launch_controls:
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 45515%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 45512%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Active.
 have[_ Capture]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3729%num 3730%num 3626%num T3730 T3626 N3729.
 have Both:lsb(Store.acc 3730%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Capture in Active. case Bit:(lsb(Store.acc 3730%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Active;first exact Bit. discriminate Active. }
 have /andP[FireBit ModeBit]:=Both.
 have[_ Fire]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3730%num 106%num 3713%num T106 T3713 N3730.
 rewrite Fire DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb in FireBit.
 have /andP[RequestBit ReadyBit]:=FireBit.
 have[ModeType ModeValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3626%num _ N3626(erefl true).
 rewrite -ModeType T3626 in ModeValue.
 have ModeWidth:size(Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite ModeValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[mode Mode]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ ModeWidth.
 rewrite Mode DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb in ModeBit. destruct mode;last discriminate ModeBit.
 have[_ NotMode]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3707%num _ N3707(erefl true).
 rewrite value_binary in NotMode. cbn[LoFirrtl.type_of_fexpr]in NotMode.
 rewrite T3626 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Mode in NotMode.
 change(Store.acc 3707%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in NotMode.
 have[_ Ready]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3657%num _ N3657(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Ready. cbn[LoFirrtl.type_of_fexpr]in Ready.
 rewrite T92 T3713 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NotMode in Ready.
 rewrite ?maxnn ?Nat.max_id -?subnE ?subnn ?zext0 in Ready.
 change(Store.acc 3657%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3713%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Ready.
 rewrite DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.fit_one ReadyBit in Ready.
 have OneReady:Store.acc 44947%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by rewrite A44947 A41565 A7949 A1070 A1069 Ready.
 rewrite A106 A105 A8174 A41691 !DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.fit_one !DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb in RequestBit.
 have OneMode:Store.acc 44942%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by rewrite A44942 A41557 A7929 A998 A997 A1778 Mode.
 have FullMode:Store.acc 45474%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by rewrite A45474 OneMode.
 have[_ First]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 45516%num 44947%num 44981%num T44947 T44981 N45516.
 rewrite OneReady RequestBit in First.
 have[_ Select]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 45515%num 45516%num 45474%num T45516 T45474 N45515.
 rewrite First FullMode in Select.
 have[_ Reject]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45513%num _ N45513(erefl true).
 rewrite value_binary in Reject. cbn[LoFirrtl.type_of_fexpr]in Reject.
 rewrite T45474 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal FullMode in Reject.
 change(Store.acc 45513%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Reject.
 have[_ Other]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 45512%num 45514%num 45513%num T45514 T45513 N45512.
 rewrite Reject in Other. cbn in Other. rewrite ?andbF in Other.
 split;[exact Select|exact Other].
Qed.
End Actual.
Print Assumptions capture_launch_controls.
End DUTMemoryQueryLaunchControls.
