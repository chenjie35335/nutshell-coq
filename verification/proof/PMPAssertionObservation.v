From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances FastLoSegments NutCoreSegmentCertificates.
From NutProof Require DUTPMPHoldBindings ReferencePMPBindings DUTFrontendOpcodeBindings ReferenceMemoryZeroWriteValues MscratchWriteOwnerZero UIntNodeEquality GPRPhaseOriginalBindings GPRPhaseOriginalInitial.
Module PMPAssertionObservation.
Module K:=DUTPMPHoldBindings.DUTPMPHoldBindings.
Module B:=ReferencePMPBindings.ReferencePMPBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.
Definition number(k:K.kind):nat:=match k with
|K.Addr3=>11
|K.Addr2=>12
|K.Addr1=>13
|K.Addr0=>14
|K.Cfg3=>15
|K.Cfg2=>16
|K.Cfg1=>17
|K.Cfg0=>18 end.
Definition dut(k:K.kind):VarOrder.T:=match k with
|K.Addr3=>8471%num
|K.Addr2=>8473%num
|K.Addr1=>8475%num
|K.Addr0=>8477%num
|K.Cfg3=>8479%num
|K.Cfg2=>8481%num
|K.Cfg1=>8483%num
|K.Cfg0=>8485%num end.
Definition predicate(k:K.kind):VarOrder.T:=match k with
|K.Addr3=>8638%num
|K.Addr2=>8640%num
|K.Addr1=>8642%num
|K.Addr0=>8644%num
|K.Cfg3=>8646%num
|K.Cfg2=>8648%num
|K.Cfg1=>8650%num
|K.Cfg0=>8652%num end.
Definition guard(k:K.kind):VarOrder.T:=match k with
|K.Addr3=>8639%num
|K.Addr2=>8641%num
|K.Addr1=>8643%num
|K.Addr0=>8645%num
|K.Cfg3=>8647%num
|K.Cfg2=>8649%num
|K.Cfg1=>8651%num
|K.Cfg0=>8653%num end.
Definition enable(k:K.kind):fexpr VarOrder.T:=match k with
|K.Addr3=>lo_assert_11_enable
|K.Addr2=>lo_assert_12_enable
|K.Addr1=>lo_assert_13_enable
|K.Addr0=>lo_assert_14_enable
|K.Cfg3=>lo_assert_15_enable
|K.Cfg2=>lo_assert_16_enable
|K.Cfg1=>lo_assert_17_enable
|K.Cfg0=>lo_assert_18_enable end.
Definition original(k:K.kind)choices phase states:Prop:=match k with
|K.Addr3=>lo_assert_backend_wbu_checker_assert_86_11 choices phase states
|K.Addr2=>lo_assert_backend_wbu_checker_assert_85_12 choices phase states
|K.Addr1=>lo_assert_backend_wbu_checker_assert_84_13 choices phase states
|K.Addr0=>lo_assert_backend_wbu_checker_assert_83_14 choices phase states
|K.Cfg3=>lo_assert_backend_wbu_checker_assert_82_15 choices phase states
|K.Cfg2=>lo_assert_backend_wbu_checker_assert_81_16 choices phase states
|K.Cfg1=>lo_assert_backend_wbu_checker_assert_80_17 choices phase states
|K.Cfg0=>lo_assert_backend_wbu_checker_assert_79_18 choices phase states end.
Definition positions:seq nat:=[::21373;21374;21375;21376;21377;21378;21379;21380;21436;21437;21438;21439;21440;21441;21442;21443;21882;21883;21884;21885;21886;21887;21888;21889;55622;55626;55630;55634;55638;55642;55646;55650;55847;55848;55849;55850;55851;55852;55853;55854;55936;55937;55938;55939;55940;55941;55942;55943;56265;56266;56267;56268;56269;56270;56271;56272;56704;56705;56706;56707;56708;56709;56710;56711].
Definition statements:seq C.stmt:=[::lo_module_0_stmt_21373;lo_module_0_stmt_21374;lo_module_0_stmt_21375;lo_module_0_stmt_21376;lo_module_0_stmt_21377;lo_module_0_stmt_21378;lo_module_0_stmt_21379;lo_module_0_stmt_21380;lo_module_0_stmt_21436;lo_module_0_stmt_21437;lo_module_0_stmt_21438;lo_module_0_stmt_21439;lo_module_0_stmt_21440;lo_module_0_stmt_21441;lo_module_0_stmt_21442;lo_module_0_stmt_21443;lo_module_0_stmt_21882;lo_module_0_stmt_21883;lo_module_0_stmt_21884;lo_module_0_stmt_21885;lo_module_0_stmt_21886;lo_module_0_stmt_21887;lo_module_0_stmt_21888;lo_module_0_stmt_21889;lo_module_0_stmt_55622;lo_module_0_stmt_55626;lo_module_0_stmt_55630;lo_module_0_stmt_55634;lo_module_0_stmt_55638;lo_module_0_stmt_55642;lo_module_0_stmt_55646;lo_module_0_stmt_55650;lo_module_0_stmt_55847;lo_module_0_stmt_55848;lo_module_0_stmt_55849;lo_module_0_stmt_55850;lo_module_0_stmt_55851;lo_module_0_stmt_55852;lo_module_0_stmt_55853;lo_module_0_stmt_55854;lo_module_0_stmt_55936;lo_module_0_stmt_55937;lo_module_0_stmt_55938;lo_module_0_stmt_55939;lo_module_0_stmt_55940;lo_module_0_stmt_55941;lo_module_0_stmt_55942;lo_module_0_stmt_55943;lo_module_0_stmt_56265;lo_module_0_stmt_56266;lo_module_0_stmt_56267;lo_module_0_stmt_56268;lo_module_0_stmt_56269;lo_module_0_stmt_56270;lo_module_0_stmt_56271;lo_module_0_stmt_56272;lo_module_0_stmt_56704;lo_module_0_stmt_56705;lo_module_0_stmt_56706;lo_module_0_stmt_56707;lo_module_0_stmt_56708;lo_module_0_stmt_56709;lo_module_0_stmt_56710;lo_module_0_stmt_56711].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition wires:seq(VarOrder.T*fgtyp):=[::(8471%num,Fuint 64);(8473%num,Fuint 64);(8475%num,Fuint 64);(8477%num,Fuint 64);(8479%num,Fuint 64);(8481%num,Fuint 64);(8483%num,Fuint 64);(8485%num,Fuint 64);(8921%num,Fuint 64);(8924%num,Fuint 64);(8927%num,Fuint 64);(8930%num,Fuint 64);(8933%num,Fuint 64);(8936%num,Fuint 64);(8939%num,Fuint 64);(8942%num,Fuint 64)].
Lemma initial_wires:all(fun f=>TE.vtyp f.1(C.type_env lo_module_0_ports nut_segment_declarations)==f.2)wires=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frame_wires:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)wires=true.
Proof. vm_compute;reflexivity. Qed.
Lemma canonical_predicates k:GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_field(predicate k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma canonical_guards k:GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_field(guard k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma original_shape k choices phase states:original k choices phase states=
 LoFormalVerification.LoFormalVerification.all_instances generated_lo_circuit 0%num(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states.
Proof. destruct k;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Lemma pending st:List.In st statements ->List.In st(C.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold C.pending;apply List.filter_In;split.
 - rewrite -slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Lemma wire_type {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)wires ->TE.vtyp id(V.view_types view)=typ.
Proof.
 move=>In. apply(A.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_wires In)=>Found. exact Found.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frame_wires In).
Qed.
Theorem delayed_observed_zero {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)k:
 Store.acc(K.target k true)(A.lane_store view)=zeros 64 ->Store.acc(dut k)(A.lane_store view)=zeros 64.
Proof.
 move=>Current. have Zero:is_zero(Store.acc(K.target k true)(A.lane_store view))=true by rewrite Current;exact(zeros_is_zero 64).
 have Out:is_zero(Store.acc(dut k)(A.lane_store view))=true.
 { destruct k;cbn[K.target K.reg dut]in Zero|-*.
 - have Z41999:=Z.ref_zero view 41999%num 41852%num Zero(V.view_nodes view 41999%num (@Eref VarOrder.T (41852%num)) ltac:(member)).
   have Z41628:=Z.connection_zero view 41628%num 41999%num Z41999(V.view_connections view 41628%num (@Eref VarOrder.T (41999%num)) ltac:(member)).
   have Z8221:=Z.connection_zero view 8221%num 41628%num Z41628(V.view_connections view 8221%num (@Eref VarOrder.T (41628%num)) ltac:(member)).
   have Z7695:=Z.ref_zero view 7695%num 8221%num Z8221(V.view_nodes view 7695%num (@Eref VarOrder.T (8221%num)) ltac:(member)).
   have Z7696:=Z.connection_zero view 7696%num 7695%num Z7695(V.view_connections view 7696%num (@Eref VarOrder.T (7695%num)) ltac:(member)).
   have Z8470:=Z.ref_zero view 8470%num 7696%num Z7696(V.view_nodes view 8470%num (@Eref VarOrder.T (7696%num)) ltac:(member)).
   have Z8471:=Z.connection_zero view 8471%num 8470%num Z8470(V.view_connections view 8471%num (@Eref VarOrder.T (8470%num)) ltac:(member)).
   exact Z8471.
 - have Z42000:=Z.ref_zero view 42000%num 41854%num Zero(V.view_nodes view 42000%num (@Eref VarOrder.T (41854%num)) ltac:(member)).
   have Z41629:=Z.connection_zero view 41629%num 42000%num Z42000(V.view_connections view 41629%num (@Eref VarOrder.T (42000%num)) ltac:(member)).
   have Z8222:=Z.connection_zero view 8222%num 41629%num Z41629(V.view_connections view 8222%num (@Eref VarOrder.T (41629%num)) ltac:(member)).
   have Z7697:=Z.ref_zero view 7697%num 8222%num Z8222(V.view_nodes view 7697%num (@Eref VarOrder.T (8222%num)) ltac:(member)).
   have Z7698:=Z.connection_zero view 7698%num 7697%num Z7697(V.view_connections view 7698%num (@Eref VarOrder.T (7697%num)) ltac:(member)).
   have Z8472:=Z.ref_zero view 8472%num 7698%num Z7698(V.view_nodes view 8472%num (@Eref VarOrder.T (7698%num)) ltac:(member)).
   have Z8473:=Z.connection_zero view 8473%num 8472%num Z8472(V.view_connections view 8473%num (@Eref VarOrder.T (8472%num)) ltac:(member)).
   exact Z8473.
 - have Z42001:=Z.ref_zero view 42001%num 41856%num Zero(V.view_nodes view 42001%num (@Eref VarOrder.T (41856%num)) ltac:(member)).
   have Z41630:=Z.connection_zero view 41630%num 42001%num Z42001(V.view_connections view 41630%num (@Eref VarOrder.T (42001%num)) ltac:(member)).
   have Z8223:=Z.connection_zero view 8223%num 41630%num Z41630(V.view_connections view 8223%num (@Eref VarOrder.T (41630%num)) ltac:(member)).
   have Z7699:=Z.ref_zero view 7699%num 8223%num Z8223(V.view_nodes view 7699%num (@Eref VarOrder.T (8223%num)) ltac:(member)).
   have Z7700:=Z.connection_zero view 7700%num 7699%num Z7699(V.view_connections view 7700%num (@Eref VarOrder.T (7699%num)) ltac:(member)).
   have Z8474:=Z.ref_zero view 8474%num 7700%num Z7700(V.view_nodes view 8474%num (@Eref VarOrder.T (7700%num)) ltac:(member)).
   have Z8475:=Z.connection_zero view 8475%num 8474%num Z8474(V.view_connections view 8475%num (@Eref VarOrder.T (8474%num)) ltac:(member)).
   exact Z8475.
 - have Z42002:=Z.ref_zero view 42002%num 41858%num Zero(V.view_nodes view 42002%num (@Eref VarOrder.T (41858%num)) ltac:(member)).
   have Z41631:=Z.connection_zero view 41631%num 42002%num Z42002(V.view_connections view 41631%num (@Eref VarOrder.T (42002%num)) ltac:(member)).
   have Z8224:=Z.connection_zero view 8224%num 41631%num Z41631(V.view_connections view 8224%num (@Eref VarOrder.T (41631%num)) ltac:(member)).
   have Z7701:=Z.ref_zero view 7701%num 8224%num Z8224(V.view_nodes view 7701%num (@Eref VarOrder.T (8224%num)) ltac:(member)).
   have Z7702:=Z.connection_zero view 7702%num 7701%num Z7701(V.view_connections view 7702%num (@Eref VarOrder.T (7701%num)) ltac:(member)).
   have Z8476:=Z.ref_zero view 8476%num 7702%num Z7702(V.view_nodes view 8476%num (@Eref VarOrder.T (7702%num)) ltac:(member)).
   have Z8477:=Z.connection_zero view 8477%num 8476%num Z8476(V.view_connections view 8477%num (@Eref VarOrder.T (8476%num)) ltac:(member)).
   exact Z8477.
 - have Z42003:=Z.ref_zero view 42003%num 41860%num Zero(V.view_nodes view 42003%num (@Eref VarOrder.T (41860%num)) ltac:(member)).
   have Z41632:=Z.connection_zero view 41632%num 42003%num Z42003(V.view_connections view 41632%num (@Eref VarOrder.T (42003%num)) ltac:(member)).
   have Z8225:=Z.connection_zero view 8225%num 41632%num Z41632(V.view_connections view 8225%num (@Eref VarOrder.T (41632%num)) ltac:(member)).
   have Z7703:=Z.ref_zero view 7703%num 8225%num Z8225(V.view_nodes view 7703%num (@Eref VarOrder.T (8225%num)) ltac:(member)).
   have Z7704:=Z.connection_zero view 7704%num 7703%num Z7703(V.view_connections view 7704%num (@Eref VarOrder.T (7703%num)) ltac:(member)).
   have Z8478:=Z.ref_zero view 8478%num 7704%num Z7704(V.view_nodes view 8478%num (@Eref VarOrder.T (7704%num)) ltac:(member)).
   have Z8479:=Z.connection_zero view 8479%num 8478%num Z8478(V.view_connections view 8479%num (@Eref VarOrder.T (8478%num)) ltac:(member)).
   exact Z8479.
 - have Z42004:=Z.ref_zero view 42004%num 41862%num Zero(V.view_nodes view 42004%num (@Eref VarOrder.T (41862%num)) ltac:(member)).
   have Z41633:=Z.connection_zero view 41633%num 42004%num Z42004(V.view_connections view 41633%num (@Eref VarOrder.T (42004%num)) ltac:(member)).
   have Z8226:=Z.connection_zero view 8226%num 41633%num Z41633(V.view_connections view 8226%num (@Eref VarOrder.T (41633%num)) ltac:(member)).
   have Z7705:=Z.ref_zero view 7705%num 8226%num Z8226(V.view_nodes view 7705%num (@Eref VarOrder.T (8226%num)) ltac:(member)).
   have Z7706:=Z.connection_zero view 7706%num 7705%num Z7705(V.view_connections view 7706%num (@Eref VarOrder.T (7705%num)) ltac:(member)).
   have Z8480:=Z.ref_zero view 8480%num 7706%num Z7706(V.view_nodes view 8480%num (@Eref VarOrder.T (7706%num)) ltac:(member)).
   have Z8481:=Z.connection_zero view 8481%num 8480%num Z8480(V.view_connections view 8481%num (@Eref VarOrder.T (8480%num)) ltac:(member)).
   exact Z8481.
 - have Z42005:=Z.ref_zero view 42005%num 41864%num Zero(V.view_nodes view 42005%num (@Eref VarOrder.T (41864%num)) ltac:(member)).
   have Z41634:=Z.connection_zero view 41634%num 42005%num Z42005(V.view_connections view 41634%num (@Eref VarOrder.T (42005%num)) ltac:(member)).
   have Z8227:=Z.connection_zero view 8227%num 41634%num Z41634(V.view_connections view 8227%num (@Eref VarOrder.T (41634%num)) ltac:(member)).
   have Z7707:=Z.ref_zero view 7707%num 8227%num Z8227(V.view_nodes view 7707%num (@Eref VarOrder.T (8227%num)) ltac:(member)).
   have Z7708:=Z.connection_zero view 7708%num 7707%num Z7707(V.view_connections view 7708%num (@Eref VarOrder.T (7707%num)) ltac:(member)).
   have Z8482:=Z.ref_zero view 8482%num 7708%num Z7708(V.view_nodes view 8482%num (@Eref VarOrder.T (7708%num)) ltac:(member)).
   have Z8483:=Z.connection_zero view 8483%num 8482%num Z8482(V.view_connections view 8483%num (@Eref VarOrder.T (8482%num)) ltac:(member)).
   exact Z8483.
 - have Z42006:=Z.ref_zero view 42006%num 41866%num Zero(V.view_nodes view 42006%num (@Eref VarOrder.T (41866%num)) ltac:(member)).
   have Z41635:=Z.connection_zero view 41635%num 42006%num Z42006(V.view_connections view 41635%num (@Eref VarOrder.T (42006%num)) ltac:(member)).
   have Z8228:=Z.connection_zero view 8228%num 41635%num Z41635(V.view_connections view 8228%num (@Eref VarOrder.T (41635%num)) ltac:(member)).
   have Z7709:=Z.ref_zero view 7709%num 8228%num Z8228(V.view_nodes view 7709%num (@Eref VarOrder.T (8228%num)) ltac:(member)).
   have Z7710:=Z.connection_zero view 7710%num 7709%num Z7709(V.view_connections view 7710%num (@Eref VarOrder.T (7709%num)) ltac:(member)).
   have Z8484:=Z.ref_zero view 8484%num 7710%num Z7710(V.view_nodes view 8484%num (@Eref VarOrder.T (7710%num)) ltac:(member)).
   have Z8485:=Z.connection_zero view 8485%num 8484%num Z8484(V.view_connections view 8485%num (@Eref VarOrder.T (8484%num)) ltac:(member)).
   exact Z8485.
 }
 have WireType:=wire_type view(dut k)(Fuint 64)ltac:(destruct k;cbn[dut wires List.In];tauto).
 have Shape:size(Store.acc(dut k)(A.lane_store view))= 64.
 { destruct k;cbn[dut]in WireType|-*.
 - have Alias:=A.lane_reference_connection view 8471%num 8470%num 64 ltac:(member)WireType.
   by rewrite Alias P.fit_uint_low size_low.
 - have Alias:=A.lane_reference_connection view 8473%num 8472%num 64 ltac:(member)WireType.
   by rewrite Alias P.fit_uint_low size_low.
 - have Alias:=A.lane_reference_connection view 8475%num 8474%num 64 ltac:(member)WireType.
   by rewrite Alias P.fit_uint_low size_low.
 - have Alias:=A.lane_reference_connection view 8477%num 8476%num 64 ltac:(member)WireType.
   by rewrite Alias P.fit_uint_low size_low.
 - have Alias:=A.lane_reference_connection view 8479%num 8478%num 64 ltac:(member)WireType.
   by rewrite Alias P.fit_uint_low size_low.
 - have Alias:=A.lane_reference_connection view 8481%num 8480%num 64 ltac:(member)WireType.
   by rewrite Alias P.fit_uint_low size_low.
 - have Alias:=A.lane_reference_connection view 8483%num 8482%num 64 ltac:(member)WireType.
   by rewrite Alias P.fit_uint_low size_low.
 - have Alias:=A.lane_reference_connection view 8485%num 8484%num 64 ltac:(member)WireType.
   by rewrite Alias P.fit_uint_low size_low. }
 have Word:=is_zero_zeros Out. by rewrite Shape in Word.
Qed.
Theorem original_from_zero {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)k:
 Store.acc(K.target k true)(A.lane_store view)=zeros 64 ->Store.acc(B.output k)(A.lane_store view)=zeros 64 ->original k choices phase states.
Proof.
 move=>DUT Ref. have DZero:=delayed_observed_zero view k DUT.
 have DT:=wire_type view(dut k)(Fuint 64)ltac:(destruct k;cbn[dut wires List.In];tauto).
 have RT:=wire_type view(B.output k)(Fuint 64)ltac:(destruct k;cbn[B.output wires List.In];tauto).
 have Node:=V.view_nodes view(predicate k)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(dut k))(@Eref VarOrder.T(B.output k)))ltac:(apply pending;destruct k;cbn[predicate dut B.output statements List.In];tauto).
 have Equal:Store.acc(dut k)(A.lane_store view)=Store.acc(B.output k)(A.lane_store view)by rewrite DZero Ref.
 have Predicate:=UIntNodeEquality.UIntNodeEquality.equal_node choices phase[::]_ _(predicate k)(dut k)(B.output k)64 DT RT Equal Node.
 rewrite original_shape. apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states x0_top_lookup x0_instance_free)).
 rewrite(V.view_root view). move=>_. split.
 - exact(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type _(canonical_predicates k)).
 - change(Some(Store.acc(predicate k)(A.lane_store view))=Some[::true]). by rewrite Predicate.
Qed.
End PMPAssertionObservation.
Print Assumptions PMPAssertionObservation.original_from_zero.
