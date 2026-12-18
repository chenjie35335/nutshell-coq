From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortShiftDUT RFPortDivUnsignedWord RFPortAdd RFPortSub RFPortCompare RFPortPaired.
From NutProof Require SLLWArithmeticFacts SRLWArithmeticFacts SRAWArithmeticFacts.
Import RFSub.
Module SUBWArithmeticFacts.

Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(subB(low 32 left)(low 32 right)).
Lemma low32_sub left right:
 low 32(LoFirrtl.subB_ext(low 32 left)(low 32 right))=subB(low 32 left)(low 32 right).
Proof.
 unfold LoFirrtl.subB_ext. rewrite !size_low maxnn.
 change(low 32(subB(zext 1(low 32 left))(zext 1(low 32 right)))=subB(low 32 left)(low 32 right)).
 have BL:32<=size(zext 1(low 32 left))by rewrite size_zext size_low.
 have BR:32<=size(zext 1(low 32 right))by rewrite size_zext size_low.
 rewrite(low_subB BL BR).
 have KL:low 32(zext 1(low 32 left))=low 32 left by rewrite -{1}(size_low 32 left)low_zext.
 have KR:low 32(zext 1(low 32 right))=low 32 right by rewrite -{1}(size_low 32 right)low_zext.
 by rewrite KL KR.
Qed.
Lemma low32_result left right:size right=64 ->
 low 32(dut_sub64_result65 left right)=subB(low 32 left)(low 32 right).
Proof.
 move=>Right.
 have Width:size(low 32 left)=size(low 32 right)by rewrite !size_low.
 apply to_Zpos_inj_ss;first by rewrite size_low size_subB !size_low ?minnn.
 rewrite /dut_sub64_result65(low_low _ (Logic.eq_refl true:32<=65))
 -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext(LoFirrtl.addB_ext left(invB right))[::true])32)
 !LoFirrtl.to_Zpos_addB_ext to_Zpos_invB(to_Zpos_subB' Width)size_low
 -(@to_Zpos_mod_pow2 left 32)-(@to_Zpos_mod_pow2 right 32)-Zminus_mod.
 change(((to_Zpos left+to_Zneg right)+1)mod 2^32=(to_Zpos left-to_Zpos right)mod 2^32)%Z.
 have Complement:=to_Zpos_add_to_Zneg right. rewrite Right in Complement.
 have Power:(2^64= 2^32*2^32)%Z by reflexivity.
 have Equal:((to_Zpos left+to_Zneg right)+1=(to_Zpos left-to_Zpos right)+(2^32)*(2^32))%Z.
 { rewrite Power in Complement. lia. }
 rewrite Equal Z.mod_add;[reflexivity|discriminate].
Qed.
Theorem dut_result left right:size right=64 ->NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(dut_sub64_result65 left right)=calculate left right.
Proof.
 move=>Right. unfold calculate,NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate. rewrite(low32_result left right Right).
 have Width:size(subB(low 32 left)(low 32 right))=32 by rewrite size_subB !size_low minnn.
 have Low:=low_size(subB(low 32 left)(low 32 right)). rewrite Width in Low.
 by rewrite Low.
Qed.
End SUBWArithmeticFacts.
Module WordWidths.
Definition sources:=[::30773%num;50550%num;52564%num;52566%num;52410%num;52377%num;52217%num;52183%num].
Definition more := [::lo_module_0_stmt_52236;lo_module_0_stmt_52237;lo_module_0_stmt_52238;lo_module_0_stmt_52239;lo_module_0_stmt_52240;lo_module_0_stmt_52241;lo_module_0_stmt_52242;lo_module_0_stmt_52243;lo_module_0_stmt_52244;lo_module_0_stmt_52245;lo_module_0_stmt_52246;lo_module_0_stmt_52247;lo_module_0_stmt_52248;lo_module_0_stmt_52249;lo_module_0_stmt_52250;lo_module_0_stmt_52251;lo_module_0_stmt_52252;lo_module_0_stmt_52253;lo_module_0_stmt_52254;lo_module_0_stmt_52255;lo_module_0_stmt_52256;lo_module_0_stmt_52257;lo_module_0_stmt_52258;lo_module_0_stmt_52259;lo_module_0_stmt_52260;lo_module_0_stmt_52261;lo_module_0_stmt_52262;lo_module_0_stmt_52263;lo_module_0_stmt_52264;lo_module_0_stmt_52265;lo_module_0_stmt_52266;lo_module_0_stmt_52267;lo_module_0_stmt_52271;lo_module_0_stmt_52272;lo_module_0_stmt_52273;lo_module_0_stmt_52274;lo_module_0_stmt_52275;lo_module_0_stmt_52276;lo_module_0_stmt_52277;lo_module_0_stmt_52278;lo_module_0_stmt_52279;lo_module_0_stmt_52280;lo_module_0_stmt_52281;lo_module_0_stmt_52282;lo_module_0_stmt_52283;lo_module_0_stmt_52284;lo_module_0_stmt_52285;lo_module_0_stmt_52286;lo_module_0_stmt_52287;lo_module_0_stmt_52288;lo_module_0_stmt_52289;lo_module_0_stmt_52290;lo_module_0_stmt_52291;lo_module_0_stmt_52292;lo_module_0_stmt_52293;lo_module_0_stmt_52294;lo_module_0_stmt_52295;lo_module_0_stmt_52296;lo_module_0_stmt_52297;lo_module_0_stmt_52298;lo_module_0_stmt_52299;lo_module_0_stmt_52300;lo_module_0_stmt_52301;lo_module_0_stmt_52302;lo_module_0_stmt_52424;lo_module_0_stmt_52425;lo_module_0_stmt_52426;lo_module_0_stmt_52427;lo_module_0_stmt_52428;lo_module_0_stmt_52429;lo_module_0_stmt_52430;lo_module_0_stmt_52431;lo_module_0_stmt_52432;lo_module_0_stmt_52433;lo_module_0_stmt_52434;lo_module_0_stmt_52435;lo_module_0_stmt_52436;lo_module_0_stmt_52437;lo_module_0_stmt_52438;lo_module_0_stmt_52439;lo_module_0_stmt_52440;lo_module_0_stmt_52441;lo_module_0_stmt_52442;lo_module_0_stmt_52443;lo_module_0_stmt_52444;lo_module_0_stmt_52445;lo_module_0_stmt_52446;lo_module_0_stmt_52447;lo_module_0_stmt_52448;lo_module_0_stmt_52449;lo_module_0_stmt_52450;lo_module_0_stmt_52451;lo_module_0_stmt_52452;lo_module_0_stmt_52453;lo_module_0_stmt_52454;lo_module_0_stmt_52455;lo_module_0_stmt_52459;lo_module_0_stmt_52460;lo_module_0_stmt_52461;lo_module_0_stmt_52462;lo_module_0_stmt_52463;lo_module_0_stmt_52464;lo_module_0_stmt_52465;lo_module_0_stmt_52466;lo_module_0_stmt_52467;lo_module_0_stmt_52468;lo_module_0_stmt_52469;lo_module_0_stmt_52470;lo_module_0_stmt_52471;lo_module_0_stmt_52472;lo_module_0_stmt_52473;lo_module_0_stmt_52474;lo_module_0_stmt_52475;lo_module_0_stmt_52476;lo_module_0_stmt_52477;lo_module_0_stmt_52478;lo_module_0_stmt_52479;lo_module_0_stmt_52480;lo_module_0_stmt_52481;lo_module_0_stmt_52482;lo_module_0_stmt_52483;lo_module_0_stmt_52484;lo_module_0_stmt_52485;lo_module_0_stmt_52486;lo_module_0_stmt_52487;lo_module_0_stmt_52488;lo_module_0_stmt_52489;lo_module_0_stmt_52490].
Lemma valid:all (check_node dictionary) more.
Proof. vm_compute;reflexivity. Qed.
Lemma widths:check_type_targets sources (Fuint 64)
 (propagate_node_types (typed_nodes++more) (frontier_type_table fields)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp lanes dictionary.
Lemma wide {choices phase previous samples states}(v:edge_view choices phase previous samples states) i:
 List.In i sources -> TE.vtyp i (view_types v)=Fuint 64.
Proof.
 have Snap:=RFStorage.snapshot v.
 move=> Member.
 apply (checked_type_targets_sound fields (typed_nodes++more) sources (Fuint 64) (view_types v));[| |exact widths|exact Member].
 - apply List.Forall_forall. move=> item In.
   apply List.in_map_iff in In as [j [<- M]]. exact (wire Snap _ _ (N.all_list_member _ _ _ _ fields_ok M)).
 - apply (formal_node_equations_give_type_equations choices phase [::] (view_types v) (lane_store v)).
   exact (equations Snap (typed_nodes++more) ltac:(by rewrite all_cat sources_ok valid)).
Qed.
End WordWidths.
Module WordReferenceNodes.
Definition nodes := [::lo_module_0_stmt_45250;lo_module_0_stmt_45251;lo_module_0_stmt_45252;lo_module_0_stmt_45253;lo_module_0_stmt_45254;lo_module_0_stmt_45255;lo_module_0_stmt_45256;lo_module_0_stmt_45257;lo_module_0_stmt_45258;lo_module_0_stmt_45260;lo_module_0_stmt_45366;lo_module_0_stmt_45367;lo_module_0_stmt_45368;lo_module_0_stmt_45369;lo_module_0_stmt_45370;lo_module_0_stmt_45371;lo_module_0_stmt_45372;lo_module_0_stmt_45373;lo_module_0_stmt_45374;lo_module_0_stmt_45376;lo_module_0_stmt_45482;lo_module_0_stmt_45483;lo_module_0_stmt_45484;lo_module_0_stmt_45485;lo_module_0_stmt_45486;lo_module_0_stmt_45487;lo_module_0_stmt_45488;lo_module_0_stmt_45489;lo_module_0_stmt_45490;lo_module_0_stmt_45492;lo_module_0_stmt_45598;lo_module_0_stmt_45599;lo_module_0_stmt_45600;lo_module_0_stmt_45601;lo_module_0_stmt_45602;lo_module_0_stmt_45603;lo_module_0_stmt_45604;lo_module_0_stmt_45605;lo_module_0_stmt_45606;lo_module_0_stmt_45607;lo_module_0_stmt_45609;lo_module_0_stmt_45716;lo_module_0_stmt_45717;lo_module_0_stmt_45718;lo_module_0_stmt_45719;lo_module_0_stmt_45720;lo_module_0_stmt_45721;lo_module_0_stmt_45722;lo_module_0_stmt_45723;lo_module_0_stmt_45724;lo_module_0_stmt_45725;lo_module_0_stmt_45726;lo_module_0_stmt_45728;lo_module_0_stmt_45838;lo_module_0_stmt_45839;lo_module_0_stmt_45840;lo_module_0_stmt_45841;lo_module_0_stmt_45842;lo_module_0_stmt_45843;lo_module_0_stmt_45844;lo_module_0_stmt_45845;lo_module_0_stmt_45846;lo_module_0_stmt_45847;lo_module_0_stmt_45848;lo_module_0_stmt_45850;lo_module_0_stmt_45960;lo_module_0_stmt_45961;lo_module_0_stmt_45962;lo_module_0_stmt_45963;lo_module_0_stmt_45964;lo_module_0_stmt_45965;lo_module_0_stmt_45966;lo_module_0_stmt_45967;lo_module_0_stmt_45968;lo_module_0_stmt_45969;lo_module_0_stmt_45971;lo_module_0_stmt_46081;lo_module_0_stmt_46082;lo_module_0_stmt_46083;lo_module_0_stmt_46084;lo_module_0_stmt_46085;lo_module_0_stmt_46086;lo_module_0_stmt_46087;lo_module_0_stmt_46088;lo_module_0_stmt_46089;lo_module_0_stmt_46090;lo_module_0_stmt_46092;lo_module_0_stmt_46202;lo_module_0_stmt_46203;lo_module_0_stmt_46204;lo_module_0_stmt_46205;lo_module_0_stmt_46206;lo_module_0_stmt_46207;lo_module_0_stmt_46208;lo_module_0_stmt_46209;lo_module_0_stmt_46210;lo_module_0_stmt_46211;lo_module_0_stmt_46212;lo_module_0_stmt_46214;lo_module_0_stmt_52116;lo_module_0_stmt_52117;lo_module_0_stmt_52118;lo_module_0_stmt_52119;lo_module_0_stmt_52120;lo_module_0_stmt_52121;lo_module_0_stmt_52122;lo_module_0_stmt_52123;lo_module_0_stmt_52125;lo_module_0_stmt_52268;lo_module_0_stmt_52269;lo_module_0_stmt_52303;lo_module_0_stmt_52304;lo_module_0_stmt_52305;lo_module_0_stmt_52306;lo_module_0_stmt_52307;lo_module_0_stmt_52308;lo_module_0_stmt_52309;lo_module_0_stmt_52310;lo_module_0_stmt_52312;lo_module_0_stmt_52456;lo_module_0_stmt_52457;lo_module_0_stmt_52491;lo_module_0_stmt_52492;lo_module_0_stmt_52493;lo_module_0_stmt_52494;lo_module_0_stmt_52495;lo_module_0_stmt_52496;lo_module_0_stmt_52497;lo_module_0_stmt_52498;lo_module_0_stmt_52500].
Definition positions:seq nat:=[::45250;45251;45252;45253;45254;45255;45256;45257;45258;45260;45366;45367;45368;45369;45370;45371;45372;45373;45374;45376;45482;45483;45484;45485;45486;45487;45488;45489;45490;45492;45598;45599;45600;45601;45602;45603;45604;45605;45606;45607;45609;45716;45717;45718;45719;45720;45721;45722;45723;45724;45725;45726;45728;45838;45839;45840;45841;45842;45843;45844;45845;45846;45847;45848;45850;45960;45961;45962;45963;45964;45965;45966;45967;45968;45969;45971;46081;46082;46083;46084;46085;46086;46087;46088;46089;46090;46092;46202;46203;46204;46205;46206;46207;46208;46209;46210;46211;46212;46214;52116;52117;52118;52119;52120;52121;52122;52123;52125;52268;52269;52303;52304;52305;52306;52307;52308;52309;52310;52312;52456;52457;52491;52492;52493;52494;52495;52496;52497;52498;52500].
Lemma positions_exact:select positions=nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:let k:=size lo_module_0_stmts in all(fun i=>i<k)positions.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma equation {choices phase previous samples states}(view:edge_view choices phase previous samples states) j sink body :
 nth (@Sskip VarOrder.T) nodes j=@Snode VarOrder.T sink body -> j<size nodes ->
 N.final_node_equation choices phase [::] (view_types view) (lane_store view) sink body.
Proof.
 move=> Select Bound. apply (S.nodes (RFStorage.snapshot view)).
 rewrite -Select. have Member:=nth_list_member _ (@Sskip VarOrder.T) nodes j Bound.
 rewrite -positions_exact in Member.
 apply (selected_nth_member (@Sskip VarOrder.T) _ positions);last exact Member.
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
End WordReferenceNodes.
Module ReferenceADDWActualArithmetic.

Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.addB_ext left right).
Lemma low32_add left right:
 low 32(LoFirrtl.addB_ext(low 32 left)(low 32 right))=low 32(LoFirrtl.addB_ext left right).
Proof.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext(low 32 left)(low 32 right))32)
 -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext left right)32) !LoFirrtl.to_Zpos_addB_ext
 -(@to_Zpos_mod_pow2 left 32)-(@to_Zpos_mod_pow2 right 32).
 rewrite -Z.add_mod;[reflexivity|discriminate].
Qed.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 58323%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 30773%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have RT:=WordWidths.wide view 50550%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have EL:=WordReferenceNodes.equation view 41 58333%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ER:=WordReferenceNodes.equation view 43 58332%num _ Logic.eq_refl Logic.eq_refl.
 have[TR VR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ER Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TR,VR. rewrite RT in TR,VR. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VR.
 have ELL:=WordReferenceNodes.equation view 42 58331%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 58331%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58333%num(ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=WordReferenceNodes.equation view 44 58330%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 58330%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58332%num(ActualRegisterLane.lane_store view))))in VRR.
 have EA:=WordReferenceNodes.equation view 45 58329%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have ET:=WordReferenceNodes.equation view 46 58328%num _ Logic.eq_refl Logic.eq_refl.
 have[TT VT]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 have SumWidth:size(Store.acc 58329%num(ActualRegisterLane.lane_store view))=33 by rewrite VA NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 58328%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(low(size(Store.acc 58329%num(ActualRegisterLane.lane_store view))-1)(Store.acc 58329%num(ActualRegisterLane.lane_store view))))in VT.
 rewrite SumWidth VA !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=33))in VT.
 have EI:=WordReferenceNodes.equation view 47 58324%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 58324%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58328%num(ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 58324%num(ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)58324%num 58327%num 58326%num 58325%num 58322%num TI IW
 (WordReferenceNodes.equation view 48 58327%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 49 58326%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 50 58325%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 51 58322%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 52 58323%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite VO Word VI VT VLL VRR VL VR !Extract /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64))low32_add.
 rewrite -(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width(LoFirrtl.addB_ext(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view))))low_size. reflexivity.
Qed.
End ReferenceADDWActualArithmetic.
Module ReferenceSUBWActualArithmetic.

Definition calculate:=SUBWArithmeticFacts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 58198%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 30773%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have RT:=WordWidths.wide view 50550%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have EL:=WordReferenceNodes.equation view 53 58208%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ER:=WordReferenceNodes.equation view 55 58207%num _ Logic.eq_refl Logic.eq_refl.
 have[TR VR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ER Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TR,VR. rewrite RT in TR,VR. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VR.
 have ELL:=WordReferenceNodes.equation view 54 58206%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 58206%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58208%num(ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=WordReferenceNodes.equation view 56 58205%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 58205%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58207%num(ActualRegisterLane.lane_store view))))in VRR.
 have EA:=WordReferenceNodes.equation view 57 58204%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have ET:=WordReferenceNodes.equation view 58 58203%num _ Logic.eq_refl Logic.eq_refl.
 have[TT VT]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 have SumWidth:size(Store.acc 58204%num(ActualRegisterLane.lane_store view))=33 by rewrite VA NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 58203%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(low(size(Store.acc 58204%num(ActualRegisterLane.lane_store view))-1)(Store.acc 58204%num(ActualRegisterLane.lane_store view))))in VT.
 rewrite SumWidth VA !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=33))in VT.
 have EI:=WordReferenceNodes.equation view 59 58199%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 58199%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58203%num(ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 58199%num(ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)58199%num 58202%num 58201%num 58200%num 58197%num TI IW
 (WordReferenceNodes.equation view 60 58202%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 61 58201%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 62 58200%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 63 58197%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 64 58198%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite VO Word VI VT VLL VRR VL VR !Extract /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64))SUBWArithmeticFacts.low32_sub.
 unfold calculate,SUBWArithmeticFacts.calculate,NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate.
 have SW:size(subB(low 32(Store.acc 30773%num(ActualRegisterLane.lane_store view)))(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))))=32 by rewrite size_subB !size_low ?minnn.
 have Keep:low 32(subB(low 32(Store.acc 30773%num(ActualRegisterLane.lane_store view)))(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))))=subB(low 32(Store.acc 30773%num(ActualRegisterLane.lane_store view)))(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))) by rewrite -{1}SW low_size.
 rewrite Keep.
 have Width:size(sext 32(subB(low 32(Store.acc 30773%num(ActualRegisterLane.lane_store view)))(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view)))))=64 by rewrite size_sext size_subB !size_low ?minnn.
 rewrite -{1}Width low_size. reflexivity.
Qed.
End ReferenceSUBWActualArithmetic.
Module ReferenceADDIWActualArithmetic.

Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.addB_ext left right).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 58802%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 58809%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 30773%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have [RT _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
   (WordReferenceNodes.equation view 0 58809%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change (TE.vtyp 58809%num (view_types view)=Fuint 32) in RT.
 have EL:=WordReferenceNodes.equation view 1 58810%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have EA:=WordReferenceNodes.equation view 2 58808%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TL RT in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have ET:=WordReferenceNodes.equation view 3 58807%num _ Logic.eq_refl Logic.eq_refl.
 have[TT VT]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 have SumWidth:size(Store.acc 58808%num(ActualRegisterLane.lane_store view))=65 by rewrite VA NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 58807%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 58808%num(ActualRegisterLane.lane_store view))-1)(Store.acc 58808%num(ActualRegisterLane.lane_store view))))in VT.
 rewrite SumWidth VA !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65))in VT.
 have EI:=WordReferenceNodes.equation view 4 58803%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 58803%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58807%num(ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 58803%num(ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)58803%num 58806%num 58805%num 58804%num 58801%num TI IW
 (WordReferenceNodes.equation view 5 58806%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 6 58805%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 7 58804%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 8 58801%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 9 58802%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite VO Word VI VT VL !Extract /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64)).
 rewrite -(ReferenceADDWActualArithmetic.low32_add(low 64(Store.acc 30773%num(ActualRegisterLane.lane_store view)))(Store.acc 58809%num(ActualRegisterLane.lane_store view)))
 (low_low _ (Logic.eq_refl true:32<=64))ReferenceADDWActualArithmetic.low32_add.
 rewrite -(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width(LoFirrtl.addB_ext(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 58809%num(ActualRegisterLane.lane_store view))))low_size. reflexivity.
Qed.
End ReferenceADDIWActualArithmetic.
Module ReferenceCADDWActualArithmetic.
Definition calculate left right:=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.addB_ext left right).
Lemma low32_add left right:
 low 32(LoFirrtl.addB_ext(low 32 left)(low 32 right))=low 32(LoFirrtl.addB_ext left right).
Proof.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext(low 32 left)(low 32 right))32)
 -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext left right)32) !LoFirrtl.to_Zpos_addB_ext
 -(@to_Zpos_mod_pow2 left 32)-(@to_Zpos_mod_pow2 right 32).
 rewrite -Z.add_mod;[reflexivity|discriminate].
Qed.
Lemma boolean_member (T:eqType)(x:T)xs : x \in xs -> List.In x xs.
Proof.
 elim:xs=>[|y ys IH];first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Equal|Member];[subst x;left;reflexivity|right;exact(IH Member)].
Qed.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 52368%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 52410%num(ActualRegisterLane.lane_store view))(Store.acc 52377%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 52410%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have RT:=WordWidths.wide view 52377%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have EL:=WordReferenceNodes.equation view 108 52409%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ER:=WordReferenceNodes.equation view 110 52376%num _ Logic.eq_refl Logic.eq_refl.
 have[TR VR]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ER Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TR,VR. rewrite RT in TR,VR. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VR.
 have ELL:=WordReferenceNodes.equation view 109 52375%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 52375%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 52409%num(ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=WordReferenceNodes.equation view 111 52374%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 52374%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 52376%num(ActualRegisterLane.lane_store view))))in VRR.
 have EA:=WordReferenceNodes.equation view 112 52373%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have ET:=WordReferenceNodes.equation view 113 52369%num _ Logic.eq_refl Logic.eq_refl.
 have[TT VT]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 have SumWidth:size(Store.acc 52373%num(ActualRegisterLane.lane_store view))=33 by rewrite VA ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 52369%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(low(size(Store.acc 52373%num(ActualRegisterLane.lane_store view))-1)(Store.acc 52373%num(ActualRegisterLane.lane_store view))))in VT.
 rewrite SumWidth VA !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=33))in VT.
 have IW:size(Store.acc 52369%num(ActualRegisterLane.lane_store view))=32 by rewrite VT size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)52369%num 52372%num 52371%num 52370%num 52367%num TT IW
 (WordReferenceNodes.equation view 114 52372%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 115 52371%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 116 52370%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 117 52367%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 118 52368%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite VO Word VT VLL VRR VL VR !Extract /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64))low32_add.
 rewrite -(Word32SignExtensionFacts.Word32SignExtensionFacts.width(LoFirrtl.addB_ext(Store.acc 52410%num(ActualRegisterLane.lane_store view))(Store.acc 52377%num(ActualRegisterLane.lane_store view))))low_size. reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceCADDWActualArithmetic.
Module ReferenceCSUBWActualArithmetic.
Definition calculate:=SUBWArithmeticFacts.calculate.
Lemma boolean_member (T:eqType)(x:T)xs : x \in xs -> List.In x xs.
Proof.
 elim:xs=>[|y ys IH];first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Equal|Member];[subst x;left;reflexivity|right;exact(IH Member)].
Qed.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 52174%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 52217%num(ActualRegisterLane.lane_store view))(Store.acc 52183%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 52217%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have RT:=WordWidths.wide view 52183%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have EL:=WordReferenceNodes.equation view 119 52216%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ER:=WordReferenceNodes.equation view 121 52182%num _ Logic.eq_refl Logic.eq_refl.
 have[TR VR]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ER Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TR,VR. rewrite RT in TR,VR. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VR.
 have ELL:=WordReferenceNodes.equation view 120 52181%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 52181%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 52216%num(ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=WordReferenceNodes.equation view 122 52180%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 52180%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 52182%num(ActualRegisterLane.lane_store view))))in VRR.
 have EA:=WordReferenceNodes.equation view 123 52179%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have ET:=WordReferenceNodes.equation view 124 52175%num _ Logic.eq_refl Logic.eq_refl.
 have[TT VT]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 have SumWidth:size(Store.acc 52179%num(ActualRegisterLane.lane_store view))=33 by rewrite VA ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 52175%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(low(size(Store.acc 52179%num(ActualRegisterLane.lane_store view))-1)(Store.acc 52179%num(ActualRegisterLane.lane_store view))))in VT.
 rewrite SumWidth VA !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=33))in VT.
 have IW:size(Store.acc 52175%num(ActualRegisterLane.lane_store view))=32 by rewrite VT size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)52175%num 52178%num 52177%num 52176%num 52173%num TT IW
 (WordReferenceNodes.equation view 125 52178%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 126 52177%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 127 52176%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 128 52173%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 129 52174%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite VO Word VT VLL VRR VL VR !Extract /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64))SUBWArithmeticFacts.low32_sub.
 unfold calculate,SUBWArithmeticFacts.calculate,Word32SignExtensionFacts.Word32SignExtensionFacts.calculate.
 have SW:size(subB(low 32(Store.acc 52217%num(ActualRegisterLane.lane_store view)))(low 32(Store.acc 52183%num(ActualRegisterLane.lane_store view))))=32 by rewrite size_subB !size_low ?minnn.
 have Keep:low 32(subB(low 32(Store.acc 52217%num(ActualRegisterLane.lane_store view)))(low 32(Store.acc 52183%num(ActualRegisterLane.lane_store view))))=subB(low 32(Store.acc 52217%num(ActualRegisterLane.lane_store view)))(low 32(Store.acc 52183%num(ActualRegisterLane.lane_store view))) by rewrite -{1}SW low_size.
 rewrite Keep.
 have Width:size(sext 32(subB(low 32(Store.acc 52217%num(ActualRegisterLane.lane_store view)))(low 32(Store.acc 52183%num(ActualRegisterLane.lane_store view)))))=64 by rewrite size_sext size_subB !size_low ?minnn.
 rewrite -{1}Width low_size. reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceCSUBWActualArithmetic.
Module ReferenceCADDIWActualArithmetic.

Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.addB_ext left right).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 52557%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 52566%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 52566%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have RT:=WordWidths.wide view 52564%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have EL:=WordReferenceNodes.equation view 99 52565%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have EA:=WordReferenceNodes.equation view 100 52563%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TL RT in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have ET:=WordReferenceNodes.equation view 101 52562%num _ Logic.eq_refl Logic.eq_refl.
 have[TT VT]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 have SumWidth:size(Store.acc 52563%num(ActualRegisterLane.lane_store view))=65 by rewrite VA NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 52562%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 52563%num(ActualRegisterLane.lane_store view))-1)(Store.acc 52563%num(ActualRegisterLane.lane_store view))))in VT.
 rewrite SumWidth VA !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65))in VT.
 have EI:=WordReferenceNodes.equation view 102 52558%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 52558%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 52562%num(ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 52558%num(ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)52558%num 52561%num 52560%num 52559%num 52556%num TI IW
 (WordReferenceNodes.equation view 103 52561%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 104 52560%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 105 52559%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 106 52556%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 107 52557%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite VO Word VI VT VL !Extract /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64)).
 rewrite -(ReferenceADDWActualArithmetic.low32_add(low 64(Store.acc 52566%num(ActualRegisterLane.lane_store view)))(Store.acc 52564%num(ActualRegisterLane.lane_store view)))
 (low_low _ (Logic.eq_refl true:32<=64))ReferenceADDWActualArithmetic.low32_add.
 rewrite -(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width(LoFirrtl.addB_ext(Store.acc 52566%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view))))low_size. reflexivity.
Qed.
End ReferenceCADDIWActualArithmetic.
Module ReferenceSLLWActualArithmetic.

Definition calculate:=SLLWArithmeticFacts.SLLWArithmeticFacts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 58074%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 30773%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have RT:=WordWidths.wide view 50550%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have EL:=WordReferenceNodes.equation view 65 58083%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ER:=WordReferenceNodes.equation view 67 58082%num _ Logic.eq_refl Logic.eq_refl.
 have[TR VR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ER Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TR,VR. rewrite RT in TR,VR. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VR.
 have ELL:=WordReferenceNodes.equation view 66 58081%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 58081%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58083%num(ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=WordReferenceNodes.equation view 68 58080%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 58080%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 58082%num(ActualRegisterLane.lane_store view))))in VRR.
 have EA:=WordReferenceNodes.equation view 69 58079%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have EI:=WordReferenceNodes.equation view 70 58075%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 58075%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58079%num(ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 58075%num(ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)58075%num 58078%num 58077%num 58076%num 58073%num TI IW
 (WordReferenceNodes.equation view 71 58078%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 72 58077%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 73 58076%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 74 58073%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 75 58074%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 have Extract5:forall word,extract 4 0 word=low 5 word by move=>word;symmetry;exact(@low_as_extract 5 word Logic.eq_refl).
 rewrite VO Word VI VA VLL VRR VL VR !Extract !Extract5 /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=63))!(low_low _ (Logic.eq_refl true:32<=64))!(low_low _ (leqnn 5))!(low_low _ (Logic.eq_refl true:5<=64)).
 change (low 64 (NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.ebinop_op Bdshl (Fuint 32) (Fuint 5) (low 32 (Store.acc 30773%num (ActualRegisterLane.lane_store view))) (low 5 (Store.acc 50550%num (ActualRegisterLane.lane_store view))))) = NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.ebinop_op Bdshl (Fuint 32) (Fuint 5) (low 32 (Store.acc 30773%num (ActualRegisterLane.lane_store view))) (low 5 (Store.acc 50550%num (ActualRegisterLane.lane_store view))))).
 exact(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 _).
Qed.
End ReferenceSLLWActualArithmetic.
Module ReferenceSRLWActualArithmetic.

Definition calculate:=SRLWArithmeticFacts.SRLWArithmeticFacts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 57950%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 30773%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have RT:=WordWidths.wide view 50550%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have EL:=WordReferenceNodes.equation view 76 57959%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ER:=WordReferenceNodes.equation view 78 57958%num _ Logic.eq_refl Logic.eq_refl.
 have[TR VR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ER Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TR,VR. rewrite RT in TR,VR. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VR.
 have ELL:=WordReferenceNodes.equation view 77 57957%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 57957%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 57959%num(ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=WordReferenceNodes.equation view 79 57956%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 57956%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 57958%num(ActualRegisterLane.lane_store view))))in VRR.
 have EA:=WordReferenceNodes.equation view 80 57955%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have EI:=WordReferenceNodes.equation view 81 57951%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 57951%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 57955%num(ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 57951%num(ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)57951%num 57954%num 57953%num 57952%num 57949%num TI IW
 (WordReferenceNodes.equation view 82 57954%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 83 57953%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 84 57952%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 85 57949%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 86 57950%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 have Extract5:forall word,extract 4 0 word=low 5 word by move=>word;symmetry;exact(@low_as_extract 5 word Logic.eq_refl).
 rewrite VO Word VI VA VLL VRR VL VR !Extract !Extract5 /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64))!(low_low _ (leqnn 5))!(low_low _ (Logic.eq_refl true:5<=64)).
 change (low 64 (NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.ebinop_op Bdshr (Fuint 32) (Fuint 5) (low 32 (Store.acc 30773%num (ActualRegisterLane.lane_store view))) (low 5 (Store.acc 50550%num (ActualRegisterLane.lane_store view))))) = NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.ebinop_op Bdshr (Fuint 32) (Fuint 5) (low 32 (Store.acc 30773%num (ActualRegisterLane.lane_store view))) (low 5 (Store.acc 50550%num (ActualRegisterLane.lane_store view))))).
 exact(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 _).
Qed.
End ReferenceSRLWActualArithmetic.
Module ReferenceSRAWActualArithmetic.

Definition calculate:=NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 57825%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 30773%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have RT:=WordWidths.wide view 50550%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have E0:=WordReferenceNodes.equation view 87 57835%num _ Logic.eq_refl Logic.eq_refl.
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E0 Logic.eq_refl.
 have E1:=WordReferenceNodes.equation view 88 57834%num _ Logic.eq_refl Logic.eq_refl.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E1 Logic.eq_refl.
 have E2:=WordReferenceNodes.equation view 89 57832%num _ Logic.eq_refl Logic.eq_refl.
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E2 Logic.eq_refl.
 have E3:=WordReferenceNodes.equation view 90 57833%num _ Logic.eq_refl Logic.eq_refl.
 have[T3 V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E3 Logic.eq_refl.
 have E4:=WordReferenceNodes.equation view 91 57831%num _ Logic.eq_refl Logic.eq_refl.
 have[T4 V4]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E4 Logic.eq_refl.
 have E5:=WordReferenceNodes.equation view 92 57830%num _ Logic.eq_refl Logic.eq_refl.
 have[T5 V5]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E5 Logic.eq_refl.
 have E6:=WordReferenceNodes.equation view 93 57826%num _ Logic.eq_refl Logic.eq_refl.
 have[T6 V6]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E6 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V0.
 change(Store.acc 57834%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 57835%num(ActualRegisterLane.lane_store view))))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T1.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite V0 Extract !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64))(low_low _ (leqnn 32))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T1 in T2,V2.
 change(Store.acc 57832%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fsint 32)(Store.acc 57834%num(ActualRegisterLane.lane_store view)))in V2.
 rewrite V1(NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.signed_fit 32 _ (size_low _ _))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite RT in T3,V3. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V3.
 change(Store.acc 57831%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 57833%num(ActualRegisterLane.lane_store view))))in V4.
 cbn[LoFirrtl.type_of_fexpr]in T4.
 rewrite V3 Extract !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:5<=64))(low_low _ (leqnn 5))in V4.
 rewrite value_binary in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T2 T4 in T5,V5. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V2 V4 in V5.
 have ShiftWidth:size(LoFirrtl.ebinop_op Bdshr (Fsint 32) (Fuint 5) (low 32 (Store.acc 30773%num (ActualRegisterLane.lane_store view))) (low 5 (Store.acc 50550%num (ActualRegisterLane.lane_store view))))=32 by rewrite /LoFirrtl.ebinop_op size_sarB size_low.
 rewrite(NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.signed_fit 32 _ ShiftWidth)in V5.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T5 in T6,V6.
 change(Store.acc 57826%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(Store.acc 57830%num(ActualRegisterLane.lane_store view)))in V6.
 have IW:size(Store.acc 57826%num(ActualRegisterLane.lane_store view))=32 by rewrite V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)57826%num 57829%num 57828%num 57827%num 57824%num T6 IW
 (WordReferenceNodes.equation view 94 57829%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 95 57828%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 96 57827%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 97 57824%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 98 57825%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 rewrite VO Word V6 V5 /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 32)).
 change (low 64 (NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.calculate (Store.acc 30773%num (ActualRegisterLane.lane_store view)) (Store.acc 50550%num (ActualRegisterLane.lane_store view))) = NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.calculate (Store.acc 30773%num (ActualRegisterLane.lane_store view)) (Store.acc 50550%num (ActualRegisterLane.lane_store view))).
 exact(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 _).
Qed.
End ReferenceSRAWActualArithmetic.
Module ReferenceSLLIWActualArithmetic.

Definition calculate:=SLLWArithmeticFacts.SLLWArithmeticFacts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 58683%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 30773%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have RT:=WordWidths.wide view 52564%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have EL:=WordReferenceNodes.equation view 10 58691%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ELL:=WordReferenceNodes.equation view 11 58690%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 58690%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58691%num(ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=WordReferenceNodes.equation view 12 58689%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 58689%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 52564%num(ActualRegisterLane.lane_store view))))in VRR.
 have EA:=WordReferenceNodes.equation view 13 58688%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have EI:=WordReferenceNodes.equation view 14 58684%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 58684%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58688%num(ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 58684%num(ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)58684%num 58687%num 58686%num 58685%num 58682%num TI IW
 (WordReferenceNodes.equation view 15 58687%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 16 58686%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 17 58685%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 18 58682%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 19 58683%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 have Extract5:forall word,extract 4 0 word=low 5 word by move=>word;symmetry;exact(@low_as_extract 5 word Logic.eq_refl).
 rewrite VO Word VI VA VLL VRR VL !Extract !Extract5 /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=63))!(low_low _ (Logic.eq_refl true:32<=64))!(low_low _ (leqnn 5)).
 change (low 64 (NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.ebinop_op Bdshl (Fuint 32) (Fuint 5) (low 32 (Store.acc 30773%num (ActualRegisterLane.lane_store view))) (low 5 (Store.acc 52564%num (ActualRegisterLane.lane_store view))))) = NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.ebinop_op Bdshl (Fuint 32) (Fuint 5) (low 32 (Store.acc 30773%num (ActualRegisterLane.lane_store view))) (low 5 (Store.acc 52564%num (ActualRegisterLane.lane_store view))))).
 exact(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 _).
Qed.
End ReferenceSLLIWActualArithmetic.
Module ReferenceSRLIWActualArithmetic.

Definition calculate:=SRLWArithmeticFacts.SRLWArithmeticFacts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 58564%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 30773%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have RT:=WordWidths.wide view 52564%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have EL:=WordReferenceNodes.equation view 20 58572%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ELL:=WordReferenceNodes.equation view 21 58571%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 58571%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58572%num(ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=WordReferenceNodes.equation view 22 58570%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 58570%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 52564%num(ActualRegisterLane.lane_store view))))in VRR.
 have EA:=WordReferenceNodes.equation view 23 58569%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have EI:=WordReferenceNodes.equation view 24 58565%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 58565%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58569%num(ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 58565%num(ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)58565%num 58568%num 58567%num 58566%num 58563%num TI IW
 (WordReferenceNodes.equation view 25 58568%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 26 58567%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 27 58566%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 28 58563%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 29 58564%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 have Extract5:forall word,extract 4 0 word=low 5 word by move=>word;symmetry;exact(@low_as_extract 5 word Logic.eq_refl).
 rewrite VO Word VI VA VLL VRR VL !Extract !Extract5 /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64))!(low_low _ (leqnn 5)).
 change (low 64 (NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.ebinop_op Bdshr (Fuint 32) (Fuint 5) (low 32 (Store.acc 30773%num (ActualRegisterLane.lane_store view))) (low 5 (Store.acc 52564%num (ActualRegisterLane.lane_store view))))) = NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.ebinop_op Bdshr (Fuint 32) (Fuint 5) (low 32 (Store.acc 30773%num (ActualRegisterLane.lane_store view))) (low 5 (Store.acc 52564%num (ActualRegisterLane.lane_store view))))).
 exact(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 _).
Qed.
End ReferenceSRLIWActualArithmetic.
Module ReferenceSRAIWActualArithmetic.

Definition calculate:=NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 58444%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view)).
Proof.
 have LT:=WordWidths.wide view 30773%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have RT:=WordWidths.wide view 52564%num ltac:(cbn [WordWidths.sources List.In];tauto).
 have E0:=WordReferenceNodes.equation view 30 58453%num _ Logic.eq_refl Logic.eq_refl.
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E0 Logic.eq_refl.
 have E1:=WordReferenceNodes.equation view 31 58452%num _ Logic.eq_refl Logic.eq_refl.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E1 Logic.eq_refl.
 have E2:=WordReferenceNodes.equation view 32 58451%num _ Logic.eq_refl Logic.eq_refl.
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E2 Logic.eq_refl.
 have E4:=WordReferenceNodes.equation view 33 58450%num _ Logic.eq_refl Logic.eq_refl.
 have[T4 V4]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E4 Logic.eq_refl.
 have E5:=WordReferenceNodes.equation view 34 58449%num _ Logic.eq_refl Logic.eq_refl.
 have[T5 V5]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E5 Logic.eq_refl.
 have E6:=WordReferenceNodes.equation view 35 58445%num _ Logic.eq_refl Logic.eq_refl.
 have[T6 V6]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E6 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V0.
 change(Store.acc 58452%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 58453%num(ActualRegisterLane.lane_store view))))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T1.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite V0 Extract !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64))(low_low _ (leqnn 32))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T1 in T2,V2.
 change(Store.acc 58451%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fsint 32)(Store.acc 58452%num(ActualRegisterLane.lane_store view)))in V2.
 rewrite V1(NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.signed_fit 32 _ (size_low _ _))in V2.
 change(Store.acc 58450%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 52564%num(ActualRegisterLane.lane_store view))))in V4.
 cbn[LoFirrtl.type_of_fexpr]in T4.
 rewrite Extract !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 5))in V4.
 rewrite value_binary in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T2 T4 in T5,V5. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V2 V4 in V5.
 have ShiftWidth:size(LoFirrtl.ebinop_op Bdshr (Fsint 32) (Fuint 5) (low 32 (Store.acc 30773%num (ActualRegisterLane.lane_store view))) (low 5 (Store.acc 52564%num (ActualRegisterLane.lane_store view))))=32 by rewrite /LoFirrtl.ebinop_op size_sarB size_low.
 rewrite(NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.signed_fit 32 _ ShiftWidth)in V5.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T5 in T6,V6.
 change(Store.acc 58445%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(Store.acc 58449%num(ActualRegisterLane.lane_store view)))in V6.
 have IW:size(Store.acc 58445%num(ActualRegisterLane.lane_store view))=32 by rewrite V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)58445%num 58448%num 58447%num 58446%num 58443%num T6 IW
 (WordReferenceNodes.equation view 36 58448%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 37 58447%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 38 58446%num _ Logic.eq_refl Logic.eq_refl)
 (WordReferenceNodes.equation view 39 58443%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=WordReferenceNodes.equation view 40 58444%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 rewrite VO Word V6 V5 /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 32)).
 change (low 64 (NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.calculate (Store.acc 30773%num (ActualRegisterLane.lane_store view)) (Store.acc 52564%num (ActualRegisterLane.lane_store view))) = NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.calculate (Store.acc 30773%num (ActualRegisterLane.lane_store view)) (Store.acc 52564%num (ActualRegisterLane.lane_store view))).
 exact(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 _).
Qed.
End ReferenceSRAIWActualArithmetic.
Print Assumptions ReferenceSRLIWActualArithmetic.actual_value.
Print Assumptions ReferenceADDIWActualArithmetic.actual_value.
Print Assumptions ReferenceCSUBWActualArithmetic.actual_value.
