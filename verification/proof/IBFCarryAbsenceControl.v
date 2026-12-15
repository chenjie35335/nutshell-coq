From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTIBFIdleTransition DUTIBFIdleSelection DUTIBFAlignedWords DUTIBFControlFields DUTIBFStateBindings DUTIBFStateInitialization TypeFlowCertificates IBFCarryPCOwnerHistory ReferenceImmediateMuxSemantics IBFHalfwordPCContract FetchRedirectCancellation ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFCarryAbsenceControl.







Definition frontier:seq(VarOrder.T*fgtyp):=[::(51294%num,Fuint 2);(51406%num,Fuint 3);(51324%num,Fuint 1);(46500%num,Fuint 4);(46570%num,Fuint 1);(46226%num,Fuint 1);(46490%num,Fuint 1);(46488%num,Fuint 1)].
Definition targets:seq VarOrder.T:=[::51437%num;51434%num;51423%num;51355%num;51403%num;51399%num;51395%num;51370%num;51369%num;51354%num;51339%num;51293%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 2)
 (TypeFlowCertificates.propagate_node_types NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.nodes(TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma control_type id:List.In id targets ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof.
 move=>Member.
 have EncodingType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true)).
 change(TE.vtyp 51324%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in EncodingType.
 have Front:TypeFlowCertificates.frontier_type_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,frontier.
   constructor;first exact(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view).
   constructor;first exact(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto)).
   constructor;first exact EncodingType.
   constructor;first by apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto.
   constructor;first by apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto.
   constructor;first by apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto.
   constructor;first by apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto.
   constructor;first by apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto.
   constructor. }
 have Types:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.nodes(NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.equations view).
 exact(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.nodes targets(Fuint 2) _ Front Types certificate id Member).
Qed.
Lemma nonwaiting_control:
 (Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 \/
  Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1) ->
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false ->
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 \/
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1.
Proof.
 move=>State NoCapture.
 have[_ E51437]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51437%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,112)51437%num((@Emux VarOrder.T (@Eref VarOrder.T (51441%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (51294%num))))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E51437. cbn[LoFirrtl.type_of_fexpr]in E51437.
 rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)in E51437.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in E51437.
 have[_ E51434]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51434%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,118)51434%num((@Emux VarOrder.T (@Eref VarOrder.T (51436%num)) (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (51437%num))))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E51434. cbn[LoFirrtl.type_of_fexpr]in E51434.
 rewrite(control_type 51437%num ltac:(cbn[targets List.In];tauto))in E51434.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in E51434.
 have[_ E51423]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51423%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,122)51423%num((@Emux VarOrder.T (@Eref VarOrder.T (51424%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (51434%num))))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E51423. cbn[LoFirrtl.type_of_fexpr]in E51423.
 rewrite(control_type 51434%num ltac:(cbn[targets List.In];tauto))in E51423.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in E51423.
 have[_ E51355]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51355%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,12)51355%num((@Emux VarOrder.T (@Eref VarOrder.T (51419%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51423%num))))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E51355. cbn[LoFirrtl.type_of_fexpr]in E51355.
 rewrite(control_type 51423%num ltac:(cbn[targets List.In];tauto))in E51355.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in E51355.
 have[_ E51403]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51403%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,27)51403%num((@Emux VarOrder.T (@Eref VarOrder.T (51409%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (51294%num))))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E51403. cbn[LoFirrtl.type_of_fexpr]in E51403.
 rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)in E51403.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in E51403.
 have[_ E51399]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51399%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,33)51399%num((@Emux VarOrder.T (@Eref VarOrder.T (51402%num)) (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (51403%num))))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E51399. cbn[LoFirrtl.type_of_fexpr]in E51399.
 rewrite(control_type 51403%num ltac:(cbn[targets List.In];tauto))in E51399.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in E51399.
 have[_ E51395]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51395%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,37)51395%num((@Emux VarOrder.T (@Eref VarOrder.T (51397%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (51399%num))))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E51395. cbn[LoFirrtl.type_of_fexpr]in E51395.
 rewrite(control_type 51399%num ltac:(cbn[targets List.In];tauto))in E51395.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in E51395.
 have[_ E51370]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51370%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,43)51370%num((@Emux VarOrder.T (@Eref VarOrder.T (51391%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51395%num))))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E51370. cbn[LoFirrtl.type_of_fexpr]in E51370.
 rewrite(control_type 51395%num ltac:(cbn[targets List.In];tauto))in E51370.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in E51370.
 have[_ E51354]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51354%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,67)51354%num((@Emux VarOrder.T (@Eref VarOrder.T (51363%num)) (@Eref VarOrder.T (51370%num)) (@Eref VarOrder.T (51369%num))))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E51354. cbn[LoFirrtl.type_of_fexpr]in E51354.
 rewrite(control_type 51370%num ltac:(cbn[targets List.In];tauto))in E51354.
 rewrite(control_type 51369%num ltac:(cbn[targets List.In];tauto))in E51354.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in E51354.
 have[_ E51339]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51339%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,76)51339%num((@Emux VarOrder.T (@Eref VarOrder.T (51345%num)) (@Eref VarOrder.T (51355%num)) (@Eref VarOrder.T (51354%num))))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E51339. cbn[LoFirrtl.type_of_fexpr]in E51339.
 rewrite(control_type 51355%num ltac:(cbn[targets List.In];tauto))in E51339.
 rewrite(control_type 51354%num ltac:(cbn[targets List.In];tauto))in E51339.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in E51339.
 have[_ E51293]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51293%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,85)51293%num((@Emux VarOrder.T (@Eref VarOrder.T (51334%num)) (@Eref VarOrder.T (51339%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false])))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E51293. cbn[LoFirrtl.type_of_fexpr]in E51293.
 rewrite(control_type 51339%num ltac:(cbn[targets List.In];tauto))in E51293.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in E51293.
 have ST:=DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view.
 have[_ S51345]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51345%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,101)51345%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (51294%num))))(erefl _)(erefl true))(erefl true).
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in S51345. cbn[LoFirrtl.type_of_fexpr]in S51345. rewrite ST in S51345.
 have[_ S51363]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51363%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,123)51363%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (51294%num))))(erefl _)(erefl true))(erefl true).
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in S51363. cbn[LoFirrtl.type_of_fexpr]in S51363. rewrite ST in S51363.
 unfold IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite in NoCapture.
 destruct State as[State|State];rewrite State in S51345,S51363.
 all: first[
 change(Store.acc 51345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in S51345;
 change(Store.acc 51363%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in S51363|
 change(Store.acc 51345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in S51345;
 change(Store.acc 51363%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in S51363].
 all: rewrite S51345 S51363 in NoCapture,E51339,E51354.
 all: rewrite E51339 ?E51354 ?E51355 ?E51423 ?E51434 ?E51437 ?E51370 ?E51395 ?E51399 ?E51403 State in E51293.
 all: case:(is_zero(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoCapture,E51293;
 case:(is_zero(Store.acc 51419%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoCapture,E51293;
 case:(is_zero(Store.acc 51424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoCapture,E51293;
 case:(is_zero(Store.acc 51391%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoCapture,E51293;
 case:(is_zero(Store.acc 51397%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoCapture,E51293;
 case:(is_zero(Store.acc 51436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in E51293;
 case:(is_zero(Store.acc 51441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in E51293;
 case:(is_zero(Store.acc 51402%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in E51293;
 case:(is_zero(Store.acc 51409%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in E51293;
 try discriminate NoCapture;
 first[left;exact E51293|right;exact E51293].
Qed.
Theorem nonwaiting_next:
 (Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 \/
  Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1) ->
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0 \/
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 1.
Proof.
 move=>State NoCapture. have Control:=nonwaiting_control State NoCapture.
 have ControlType:=control_type 51293%num ltac:(cbn[targets List.In];tauto).
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 unfold NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ControlType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?maxnn ?subnn ?zext0 in Value.
 have Same:=Some_inj Value. rewrite -Same in Next.
 destruct Control as[Control|Control];rewrite Control in Next;
 case:(is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;
 first[left;exact Next|right;exact Next].
Qed.
End Actual.
Print Assumptions nonwaiting_next.
End IBFCarryAbsenceControl.
