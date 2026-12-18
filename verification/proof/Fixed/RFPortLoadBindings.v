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
From NutFixed Require Import CheckerSnapshot.
Module DUTLoadResultRouteBindings.
Definition wires : seq (VarOrder.T * fgtyp) := [::(1064%num,Fuint 64);(8346%num,Fuint 64);(76060%num,Fuint 64);(80159%num,Fuint 64);(80169%num,Fuint 7);(80172%num,Fuint 64);(80448%num,Fuint 64);(80459%num,Fuint 64);(80150%num,Fuint 64);(80212%num,Fuint 64);(76392%num,Fuint 64)].
Definition wire_check (kv:VarOrder.T*fgtyp) := match kv.2 with Fuint width=>check_wire CheckerSnapshot.CheckerSnapshot.table CheckerSnapshot.CheckerSnapshot.base kv.1 width|_=>false end.
Lemma wires_ok : all wire_check wires=true.
Proof. vm_compute. reflexivity. Qed.
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18057;lo_module_0_stmt_18058;lo_module_0_stmt_18059;lo_module_0_stmt_18060;lo_module_0_stmt_18061;lo_module_0_stmt_18062;lo_module_0_stmt_18063;lo_module_0_stmt_18064;lo_module_0_stmt_18065;lo_module_0_stmt_18066;lo_module_0_stmt_18067;lo_module_0_stmt_18068;lo_module_0_stmt_18069;lo_module_0_stmt_18070;lo_module_0_stmt_18071;lo_module_0_stmt_18072;lo_module_0_stmt_18073;lo_module_0_stmt_18074;lo_module_0_stmt_18075;lo_module_0_stmt_18076;lo_module_0_stmt_18077;lo_module_0_stmt_18078;lo_module_0_stmt_18079;lo_module_0_stmt_18080;lo_module_0_stmt_18081;lo_module_0_stmt_18082;lo_module_0_stmt_18083;lo_module_0_stmt_18084;lo_module_0_stmt_18085;lo_module_0_stmt_18086;lo_module_0_stmt_18087;lo_module_0_stmt_18088;lo_module_0_stmt_18089;lo_module_0_stmt_18090;lo_module_0_stmt_18091;lo_module_0_stmt_18092;lo_module_0_stmt_18093;lo_module_0_stmt_18094;lo_module_0_stmt_18095;lo_module_0_stmt_18096;lo_module_0_stmt_18097;lo_module_0_stmt_18098;lo_module_0_stmt_18099;lo_module_0_stmt_18100;lo_module_0_stmt_18101;lo_module_0_stmt_18102;lo_module_0_stmt_18103;lo_module_0_stmt_18104;lo_module_0_stmt_18105;lo_module_0_stmt_18106;lo_module_0_stmt_18107;lo_module_0_stmt_18108;lo_module_0_stmt_18109;lo_module_0_stmt_18110;lo_module_0_stmt_18111;lo_module_0_stmt_18112;lo_module_0_stmt_18113;lo_module_0_stmt_18114;lo_module_0_stmt_18115;lo_module_0_stmt_18116;lo_module_0_stmt_18117;lo_module_0_stmt_18118;lo_module_0_stmt_18119;lo_module_0_stmt_18120;lo_module_0_stmt_18121;lo_module_0_stmt_18122;lo_module_0_stmt_18123;lo_module_0_stmt_18124;lo_module_0_stmt_18125;lo_module_0_stmt_18126;lo_module_0_stmt_18127;lo_module_0_stmt_18128;lo_module_0_stmt_18129;lo_module_0_stmt_18130;lo_module_0_stmt_18131;lo_module_0_stmt_18132;lo_module_0_stmt_18133;lo_module_0_stmt_18134;lo_module_0_stmt_18135;lo_module_0_stmt_18136;lo_module_0_stmt_18137;lo_module_0_stmt_18138;lo_module_0_stmt_18139;lo_module_0_stmt_18140;lo_module_0_stmt_18141;lo_module_0_stmt_18142;lo_module_0_stmt_18143;lo_module_0_stmt_18162;lo_module_0_stmt_18163;lo_module_0_stmt_18164;lo_module_0_stmt_18512;lo_module_0_stmt_18513;lo_module_0_stmt_18215;lo_module_0_stmt_18529;lo_module_0_stmt_18562;lo_module_0_stmt_23523;lo_module_0_stmt_94110].
Definition positions : seq nat := [::18057;18058;18059;18060;18061;18062;18063;18064;18065;18066;18067;18068;18069;18070;18071;18072;18073;18074;18075;18076;18077;18078;18079;18080;18081;18082;18083;18084;18085;18086;18087;18088;18089;18090;18091;18092;18093;18094;18095;18096;18097;18098;18099;18100;18101;18102;18103;18104;18105;18106;18107;18108;18109;18110;18111;18112;18113;18114;18115;18116;18117;18118;18119;18120;18121;18122;18123;18124;18125;18126;18127;18128;18129;18130;18131;18132;18133;18134;18135;18136;18137;18138;18139;18140;18141;18142;18143;18162;18163;18164;18512;18513;18215;18529;18562;23523;94110].
Lemma selected_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds : all (fun i=>i<size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter : all DUTALUBitwise64Bindings.x0_pending_filter statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma selected_nth_member {A : Type} (default : A) xs indices :
 (forall i, List.In i indices -> (i < size xs)%nat) ->
 forall x, List.In x (map (nth default xs) indices) -> List.In x xs.
Proof.
 intros Bounds x Member. apply List.in_map_iff in Member as [i [Equal Member]].
 subst x. exact (nth_list_member _ _ _ _ (Bounds i Member)).
Qed.
Lemma member_pending st : List.In st statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Member' := Member. rewrite <- selected_slice in Member'.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + intros i In. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Member'.
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Ltac member := apply member_pending; cbn [statements List.In]; tauto.
Lemma wire_type choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In(identifier,Fuint width)wires -> TE.vtyp identifier(ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=>Member. have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ wires_ok Member.
 exact (CheckerRows.CheckerRows.wire (RFStorage.snapshot view) _ _ Check).
Qed.
Print Assumptions wire_type.
End DUTLoadResultRouteBindings.
Module DUTLoadFormatGuards.
Inductive kind:=SignedByte|SignedHalf|SignedWord|UnsignedByte|UnsignedHalf|UnsignedWord.
Definition code k:=match k with SignedByte=>0|SignedHalf=>1|SignedWord=>2|UnsignedByte=>4|UnsignedHalf=>5|UnsignedWord=>6 end.
Definition literal_width k:=match k with SignedByte|SignedHalf=>1|SignedWord=>2|_=>3 end.
Definition guard k:VarOrder.T:=match k with SignedByte=>80559%num|SignedHalf=>80557%num|SignedWord=>80555%num|UnsignedByte=>80553%num|UnsignedHalf=>80551%num|UnsignedWord=>80549%num end.
Definition hit row selected:=if code row==code selected then[::true]else[::false].





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_guard {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)row selected:
 Store.acc 80169%num(ActualRegisterLane.lane_store view)=from_nat 7(code selected) ->
 Store.acc(guard row)(ActualRegisterLane.lane_store view)=hit row selected.
Proof.
 move=>Function.
 have SourceType:TE.vtyp 80169%num(ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply DUTLoadResultRouteBindings.wire_type;unfold DUTLoadResultRouteBindings.wires;cbn[List.In];tauto. }
 have Member:List.In(@Snode VarOrder.T(guard row)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(literal_width row))(from_nat(literal_width row)(code row)))(@Eref VarOrder.T 80169%num)))DUTLoadResultRouteBindings.statements.
 { destruct row;unfold guard,literal_width,code;unfold DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]). }
 have N:=ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Function in Value.
 destruct row,selected;exact Value.
Qed.
End DUTLoadFormatGuards.
