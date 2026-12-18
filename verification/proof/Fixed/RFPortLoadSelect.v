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
From NutFixed Require Import RFPortLoadBindings RFPortLoadFormats TypeReadySlice.
Module DUTLoadFormatSelectorTypes.


Definition candidates : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18057;lo_module_0_stmt_18058;lo_module_0_stmt_18059;lo_module_0_stmt_18060;lo_module_0_stmt_18061;lo_module_0_stmt_18062;lo_module_0_stmt_18063;lo_module_0_stmt_18064;lo_module_0_stmt_18065;lo_module_0_stmt_18066;lo_module_0_stmt_18067;lo_module_0_stmt_18068;lo_module_0_stmt_18069;lo_module_0_stmt_18070;lo_module_0_stmt_18071;lo_module_0_stmt_18072;lo_module_0_stmt_18073;lo_module_0_stmt_18074;lo_module_0_stmt_18075;lo_module_0_stmt_18076;lo_module_0_stmt_18077;lo_module_0_stmt_18078;lo_module_0_stmt_18079;lo_module_0_stmt_18080;lo_module_0_stmt_18081;lo_module_0_stmt_18082;lo_module_0_stmt_18083;lo_module_0_stmt_18084;lo_module_0_stmt_18085;lo_module_0_stmt_18086;lo_module_0_stmt_18087;lo_module_0_stmt_18088;lo_module_0_stmt_18089;lo_module_0_stmt_18090;lo_module_0_stmt_18091;lo_module_0_stmt_18092;lo_module_0_stmt_18093;lo_module_0_stmt_18094;lo_module_0_stmt_18095;lo_module_0_stmt_18096;lo_module_0_stmt_18097;lo_module_0_stmt_18098;lo_module_0_stmt_18099;lo_module_0_stmt_18100;lo_module_0_stmt_18101;lo_module_0_stmt_18102;lo_module_0_stmt_18103;lo_module_0_stmt_18104;lo_module_0_stmt_18105;lo_module_0_stmt_18106;lo_module_0_stmt_18107;lo_module_0_stmt_18108;lo_module_0_stmt_18109;lo_module_0_stmt_18110;lo_module_0_stmt_18111;lo_module_0_stmt_18112;lo_module_0_stmt_18113;lo_module_0_stmt_18114;lo_module_0_stmt_18115;lo_module_0_stmt_18116;lo_module_0_stmt_18117;lo_module_0_stmt_18118;lo_module_0_stmt_18119;lo_module_0_stmt_18120;lo_module_0_stmt_18121;lo_module_0_stmt_18122;lo_module_0_stmt_18123;lo_module_0_stmt_18124;lo_module_0_stmt_18125;lo_module_0_stmt_18126;lo_module_0_stmt_18127;lo_module_0_stmt_18128;lo_module_0_stmt_18129;lo_module_0_stmt_18130;lo_module_0_stmt_18131;lo_module_0_stmt_18132;lo_module_0_stmt_18133;lo_module_0_stmt_18134;lo_module_0_stmt_18135;lo_module_0_stmt_18136;lo_module_0_stmt_18137;lo_module_0_stmt_18138;lo_module_0_stmt_18139;lo_module_0_stmt_18140;lo_module_0_stmt_18141;lo_module_0_stmt_18142;lo_module_0_stmt_18143;lo_module_0_stmt_18162;lo_module_0_stmt_18163;lo_module_0_stmt_18164;lo_module_0_stmt_18512;lo_module_0_stmt_18513].
Definition targets:seq VarOrder.T:=[::80558%num;80556%num;80554%num;80552%num;80550%num;80548%num;80547%num;80546%num;80544%num;80542%num;80540%num;80538%num;80545%num;80543%num;80541%num;80539%num;80520%num].
Definition frontiers_table := DUTLoadResultRouteBindings.wires.
Definition nodes := TypeReadySlice.TypeReadySlice.nodes candidates (frontier_type_table frontiers_table).
Lemma type_certificate : check_type_targets targets (Fuint 64)
 (propagate_node_types nodes (frontier_type_table frontiers_table))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodes_subset st : List.In st nodes -> List.In st candidates.
Proof. exact (@TypeReadySlice.TypeReadySlice.member candidates (frontier_type_table frontiers_table) st). Qed.
Definition candidate_indices : seq nat := [::0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19;20;21;22;23;24;25;26;27;28;29;30;31;32;33;34;35;36;37;38;39;40;41;42;43;44;45;46;47;48;49;50;51;52;53;54;55;56;57;58;59;60;61;62;63;64;65;66;67;68;69;70;71;72;73;74;75;76;77;78;79;80;81;82;83;84;85;86;87;88;89;90;91].
Lemma candidate_slice : map (nth (@Sskip VarOrder.T) DUTLoadResultRouteBindings.statements) candidate_indices = candidates.
Proof. vm_compute. reflexivity. Qed.
Lemma candidate_bounds : all (fun i=>i<size DUTLoadResultRouteBindings.statements) candidate_indices=true.
Proof. vm_compute. reflexivity. Qed.
Lemma candidate_member st : List.In st candidates -> List.In st DUTLoadResultRouteBindings.statements.
Proof.
 move=>Member. rewrite -candidate_slice in Member.
 apply (DUTLoadResultRouteBindings.selected_nth_member (@Sskip VarOrder.T) DUTLoadResultRouteBindings.statements candidate_indices).
 - move=>i In. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ candidate_bounds In).
 - exact Member.
Qed.
Local Opaque nodes candidates candidate_indices.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.view_types view) frontiers_table.
Proof.
 unfold frontier_type_facts,frontiers_table,DUTLoadResultRouteBindings.wires.
 repeat (apply List.Forall_cons; [apply DUTLoadResultRouteBindings.wire_type; cbn [DUTLoadResultRouteBindings.wires List.In];tauto|]).
 constructor.
Qed.
Lemma equations choices phase previous inputs states (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st DUTLoadResultRouteBindings.statements.
 { exact (candidate_member st (nodes_subset st Member)). }
 have Pending:=DUTLoadResultRouteBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem actual_type choices phase previous inputs states (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 apply (checked_type_targets_sound frontiers_table nodes targets (Fuint 64) (ActualFlatEdgeView.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions actual_type.
End DUTLoadFormatSelectorTypes.
Module DUTLoadNarrowFormatSelect.









Definition calculate k word:=match k with
 DUTLoadFormatGuards.SignedByte=>sext 56(low 8 word)|DUTLoadFormatGuards.SignedHalf=>sext 48(low 16 word)|DUTLoadFormatGuards.SignedWord=>sext 32(low 32 word)|
 DUTLoadFormatGuards.UnsignedByte=>zext 56(low 8 word)|DUTLoadFormatGuards.UnsignedHalf=>zext 48(low 16 word)|DUTLoadFormatGuards.UnsignedWord=>zext 32(low 32 word)end.
Lemma calculate_size k word:size(calculate k word)=64.
Proof. destruct k;unfold calculate;first[by rewrite size_sext size_low|by rewrite size_zext size_low]. Qed.
Lemma or_left_fit word:firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof.
 have Width:size(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)=64 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Same:=or0B(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word). rewrite Width in Same.
 by rewrite Same NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma or_right_fit word:firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(orB(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)(zeros 64))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof.
 have Width:size(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)=64 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Same:=orB0(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word). rewrite Width in Same.
 by rewrite Same NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma or_zero:firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(zeros 64))=zeros 64.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=apply DUTLoadFormatSelectorTypes.actual_type;unfold DUTLoadFormatSelectorTypes.targets;cbn[List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)DUTLoadResultRouteBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)store sink expr.
Proof. move=>Member. exact(ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member)). Qed.
Lemma gate64 sink guard source:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint 1)[::false])))DUTLoadResultRouteBindings.statements ->
 TE.vtyp source(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 Store.acc sink store=if is_zero(Store.acc guard store)then zeros 64 else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc source store).
Proof.
 move=>Member SourceType.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation _ _ Member)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc guard store)then zext 0(Store.acc source store)else zext 63(zext 0[::false])))in Value.
 rewrite !zext0 in Value.
 case:(is_zero(Store.acc guard store))in Value|-*;exact Value.
Qed.
Lemma or64 sink left right:
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)))DUTLoadResultRouteBindings.statements ->
 TE.vtyp left(ActualFlatEdgeView.view_types view)=Fuint 64 ->TE.vtyp right(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(orB(Store.acc left store)(Store.acc right store)).
Proof.
 move=>Member Left Right.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation _ _ Member)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite ?maxnn ?subnn ?zext0 in Value.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(orB(Store.acc left store)(Store.acc right store)))in Value.
 exact Value.
Qed.
Theorem actual_narrow_format selected:
 Store.acc 80169%num store=from_nat 7(DUTLoadFormatGuards.code selected) ->
 Store.acc 80518%num store=calculate selected(Store.acc 80561%num store).
Proof.
 move=>Function.
 have B8:=gate64 80547%num 80559%num 80558%num ltac:(member)ltac:(typ).
 have B16:=gate64 80546%num 80557%num 80556%num ltac:(member)ltac:(typ).
 have B32:=gate64 80544%num 80555%num 80554%num ltac:(member)ltac:(typ).
 have U8:=gate64 80542%num 80553%num 80552%num ltac:(member)ltac:(typ).
 have U16:=gate64 80540%num 80551%num 80550%num ltac:(member)ltac:(typ).
 have U32:=gate64 80538%num 80549%num 80548%num ltac:(member)ltac:(typ).
 have O1:=or64 80545%num 80547%num 80546%num ltac:(member)ltac:(typ)ltac:(typ).
 have O2:=or64 80543%num 80545%num 80544%num ltac:(member)ltac:(typ)ltac:(typ).
 have O3:=or64 80541%num 80543%num 80542%num ltac:(member)ltac:(typ)ltac:(typ).
 have O4:=or64 80539%num 80541%num 80540%num ltac:(member)ltac:(typ)ltac:(typ).
 have O5:=or64 80520%num 80539%num 80538%num ltac:(member)ltac:(typ)ltac:(typ).
 have N:=equation 80518%num (@Eref VarOrder.T 80520%num)ltac:(member).
 have[_ Alias]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 have SourceType:TE.vtyp 80520%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 cbn[LoFirrtl.type_of_fexpr]in Alias. rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Alias.
 rewrite Alias O5 O4 O3 O2 O1 B8 B16 B32 U8 U16 U32.
 rewrite(DUTLoadFormatGuards.actual_guard view DUTLoadFormatGuards.SignedByte selected Function)(DUTLoadFormatGuards.actual_guard view DUTLoadFormatGuards.SignedHalf selected Function)(DUTLoadFormatGuards.actual_guard view DUTLoadFormatGuards.SignedWord selected Function)(DUTLoadFormatGuards.actual_guard view DUTLoadFormatGuards.UnsignedByte selected Function)(DUTLoadFormatGuards.actual_guard view DUTLoadFormatGuards.UnsignedHalf selected Function)(DUTLoadFormatGuards.actual_guard view DUTLoadFormatGuards.UnsignedWord selected Function).
 rewrite(DUTLoadSignedFormats.signed8 view)(DUTLoadSignedFormats.signed16 view)(DUTLoadSignedFormats.signed32 view)(DUTLoadUnsignedFormats.unsigned8 view)(DUTLoadUnsignedFormats.unsigned16 view)(DUTLoadUnsignedFormats.unsigned32 view).
 destruct selected;cbn[DUTLoadFormatGuards.hit DUTLoadFormatGuards.code calculate];
 repeat(first[rewrite or_left_fit|rewrite or_right_fit|rewrite or_zero|rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent]);
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width;first[by rewrite size_sext size_low|by rewrite size_zext size_low].
Qed.
End Actual.
Print Assumptions actual_narrow_format.
End DUTLoadNarrowFormatSelect.
