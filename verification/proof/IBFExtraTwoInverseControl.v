From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From nbits Require Import NBits.
From NutProof Require UIntForwardingFacts IBFExtraOffsetRegisterStep.
From NutProof Require IBFExtraOffsetTwoAdvance IBFCarryAbsenceControl DUTIBFIdleSelection DUTIBFAlignedWords DUTIBFInputTypes DUTIBFControlFields ReferenceImmediateMuxSemantics TypeFlowCertificates.
Module IBFExtraTwoInverseControl.







Definition frontier:seq(VarOrder.T*fgtyp):=(51292%num,Fuint 3)::NutProof.IBFCarryAbsenceControl.IBFCarryAbsenceControl.frontier.
Definition fields:seq(VarOrder.T*fgtyp):=[::(51524%num,Fuint 1);(51526%num,Fuint 1);(51525%num,Fuint 1);(51523%num,Fuint 1);(51518%num,Fuint 1);(51520%num,Fuint 1);(51522%num,Fuint 1);(51521%num,Fuint 1);(51519%num,Fuint 1);(51517%num,Fuint 1);(51513%num,Fuint 1);(51515%num,Fuint 1);(51516%num,Fuint 1);(51514%num,Fuint 1);(51512%num,Fuint 1);(51510%num,Fuint 1);(51511%num,Fuint 1);(51509%num,Fuint 1);(51410%num,Fuint 1);(51506%num,Fuint 1);(51508%num,Fuint 1);(51507%num,Fuint 1);(51505%num,Fuint 1);(51500%num,Fuint 1);(51502%num,Fuint 1);(51504%num,Fuint 1);(51503%num,Fuint 1);(51501%num,Fuint 1);(51499%num,Fuint 1);(51493%num,Fuint 1);(51498%num,Fuint 1);(51497%num,Fuint 1);(51495%num,Fuint 1);(51496%num,Fuint 1);(51494%num,Fuint 1);(51492%num,Fuint 1);(51407%num,Fuint 1);(51491%num,Fuint 1);(51490%num,Fuint 1);(51488%num,Fuint 1);(51489%num,Fuint 1);(51487%num,Fuint 1);(51400%num,Fuint 1);(51486%num,Fuint 1);(51485%num,Fuint 1);(51484%num,Fuint 1);(51483%num,Fuint 1);(51396%num,Fuint 1);(51334%num,Fuint 1);(51345%num,Fuint 1);(51442%num,Fuint 1);(51441%num,Fuint 1);(51437%num,Fuint 2);(51440%num,Fuint 1);(51436%num,Fuint 1);(51439%num,Fuint 3);(51438%num,Fuint 4);(51435%num,Fuint 3);(51434%num,Fuint 2);(51353%num,Fuint 3);(51424%num,Fuint 1);(51423%num,Fuint 2);(51363%num,Fuint 1);(51378%num,Fuint 1);(51386%num,Fuint 1);(51419%num,Fuint 1);(51355%num,Fuint 2);(51411%num,Fuint 1);(51409%num,Fuint 1);(51403%num,Fuint 2);(51408%num,Fuint 1);(51402%num,Fuint 1);(51405%num,Fuint 3);(51404%num,Fuint 4);(51401%num,Fuint 3);(51399%num,Fuint 2);(51368%num,Fuint 3);(51397%num,Fuint 1);(51395%num,Fuint 2);(51391%num,Fuint 1);(51370%num,Fuint 2);(51388%num,Fuint 1);(51380%num,Fuint 2);(51377%num,Fuint 3);(51387%num,Fuint 1);(51385%num,Fuint 2);(51379%num,Fuint 2);(51369%num,Fuint 2);(51367%num,Fuint 3);(51354%num,Fuint 2);(51352%num,Fuint 3);(51339%num,Fuint 2);(51338%num,Fuint 3);(51293%num,Fuint 2);(51291%num,Fuint 3)].
Lemma certificate:all(fun item=>TypeFlowCertificates.check_type_targets[::item.1]item.2
 (TypeFlowCertificates.propagate_node_types NutProof.IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.nodes(TypeFlowCertificates.frontier_type_table frontier)))fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma actual_type{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member.
 have[Encoding _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true).
 change(TE.vtyp 51324%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in Encoding.
 have Front:TypeFlowCertificates.frontier_type_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,frontier,NutProof.IBFCarryAbsenceControl.IBFCarryAbsenceControl.frontier.
   constructor;first exact(DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto)).
   constructor;first exact(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view).
   constructor;first exact(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto)).
   constructor;first exact Encoding.
   constructor;first exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46500%num(Fuint 4)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   constructor;first exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46570%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   constructor;first exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   constructor;first exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   constructor;first exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)). constructor. }
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)NutProof.IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.nodes(NutProof.IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.equations view).
 exact(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.nodes[::id]typ _ Front Equations (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ certificate Member) id (or_introl Logic.eq_refl)).
Qed.


Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma value_51442:Store.acc 51442%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,110)51442%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T46490:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46490 in Value.
 have T46226:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46226 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value. exact Value.
Qed.
Lemma value_51440:Store.acc 51440%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,113)51440%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T46490:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46490 in Value.
 have T46226:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46226 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value. exact Value.
Qed.
Lemma value_51411:Store.acc 51411%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,25)51411%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T46490:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46490 in Value.
 have T46226:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46226 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value. exact Value.
Qed.
Lemma value_51408:Store.acc 51408%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,28)51408%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T46490:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46490 in Value.
 have T46226:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46226 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value. exact Value.
Qed.
Lemma value_51388:Store.acc 51388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,50)51388%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T46490:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46490 in Value.
 have T46226:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46226 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value. exact Value.
Qed.
Lemma value_51387:Store.acc 51387%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,53)51387%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T46490:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46490 in Value.
 have T46226:=NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite ?T46226 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value. exact Value.
Qed.
Lemma value_51441:Store.acc 51441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 51442%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 51410%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,111)51441%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51442:=actual_type view 51442%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51442 in Value.
 have T51410:=actual_type view 51410%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51410 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value. exact Value.
Qed.
Lemma value_51436:Store.acc 51436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 51440%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 51407%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,114)51436%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51440:=actual_type view 51440%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51440 in Value.
 have T51407:=actual_type view 51407%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51407 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value. exact Value.
Qed.
Lemma value_51409:Store.acc 51409%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 51411%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 51410%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,26)51409%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51411:=actual_type view 51411%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51411 in Value.
 have T51410:=actual_type view 51410%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51410 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value. exact Value.
Qed.
Lemma value_51402:Store.acc 51402%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 51408%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 51407%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,29)51402%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
rewrite value_binary in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51408:=actual_type view 51408%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51408 in Value.
 have T51407:=actual_type view 51407%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51407 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value. exact Value.
Qed.
Lemma value_51437:Store.acc 51437%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [:: false; false]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,112)51437%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51441:=actual_type view 51441%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51441 in Value.
 have T51294:=DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view.
 rewrite ?T51294 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51434:Store.acc 51434%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51437%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [:: true; false]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,118)51434%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51436:=actual_type view 51436%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51436 in Value.
 have T51437:=actual_type view 51437%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51437 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51423:Store.acc 51423%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51434%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [:: false; true]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,122)51423%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51424:=actual_type view 51424%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51424 in Value.
 have T51434:=actual_type view 51434%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51434 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51355:Store.acc 51355%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51419%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51423%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [:: true; true]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,12)51355%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51419:=actual_type view 51419%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51419 in Value.
 have T51423:=actual_type view 51423%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51423 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51419%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51403:Store.acc 51403%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51409%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [:: false; false]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,27)51403%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51409:=actual_type view 51409%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51409 in Value.
 have T51294:=DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view.
 rewrite ?T51294 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51409%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51399:Store.acc 51399%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51402%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51403%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [:: true; false]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,33)51399%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51402:=actual_type view 51402%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51402 in Value.
 have T51403:=actual_type view 51403%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51403 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51402%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51395:Store.acc 51395%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51397%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51399%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [:: false; true]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,37)51395%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51397:=actual_type view 51397%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51397 in Value.
 have T51399:=actual_type view 51399%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51399 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51397%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51370:Store.acc 51370%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51391%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51395%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [:: true; true]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,43)51370%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51391:=actual_type view 51391%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51391 in Value.
 have T51395:=actual_type view 51395%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51395 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51391%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51380:Store.acc 51380%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [:: true; false]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,51)51380%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51388:=actual_type view 51388%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51388 in Value.
 have T51294:=DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view.
 rewrite ?T51294 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51385:Store.acc 51385%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51387%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [:: false; false]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,54)51385%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51387:=actual_type view 51387%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51387 in Value.
 have T51294:=DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view.
 rewrite ?T51294 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51387%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51379:Store.acc 51379%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51386%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 51385%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,58)51379%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51386:=actual_type view 51386%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51386 in Value.
 have T51385:=actual_type view 51385%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51385 in Value.
 have T51294:=DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view.
 rewrite ?T51294 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51386%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51369:Store.acc 51369%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51378%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51379%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 51380%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,62)51369%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51378:=actual_type view 51378%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51378 in Value.
 have T51380:=actual_type view 51380%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51380 in Value.
 have T51379:=actual_type view 51379%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51379 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51378%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51354:Store.acc 51354%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51363%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51369%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 51370%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,67)51354%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51363:=actual_type view 51363%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51363 in Value.
 have T51370:=actual_type view 51370%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51370 in Value.
 have T51369:=actual_type view 51369%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51369 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51363%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51339:Store.acc 51339%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51354%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 51355%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,76)51339%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51345:=actual_type view 51345%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51345 in Value.
 have T51355:=actual_type view 51355%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51355 in Value.
 have T51354:=actual_type view 51354%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51354 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51293:Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then [:: false; false] else Store.acc 51339%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,85)51293%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51334:=actual_type view 51334%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51334 in Value.
 have T51339:=actual_type view 51339%num(Fuint 2)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51339 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51353:Store.acc 51353%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(if is_zero(Store.acc 51436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 51435%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,119)51353%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51436:=actual_type view 51436%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51436 in Value.
 have T51435:=actual_type view 51435%num(Fuint 3)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51435 in Value.
 have T51292:=DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto).
 rewrite ?T51292 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51368:Store.acc 51368%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(if is_zero(Store.acc 51402%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 51401%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,34)51368%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51402:=actual_type view 51402%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51402 in Value.
 have T51401:=actual_type view 51401%num(Fuint 3)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51401 in Value.
 have T51292:=DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto).
 rewrite ?T51292 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51402%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51377:Store.acc 51377%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(if is_zero(Store.acc 51388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [:: false; true]).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,52)51377%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51388:=actual_type view 51388%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51388 in Value.
 have T51292:=DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto).
 rewrite ?T51292 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51367:Store.acc 51367%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(if is_zero(Store.acc 51378%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 51377%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,63)51367%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51378:=actual_type view 51378%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51378 in Value.
 have T51377:=actual_type view 51377%num(Fuint 3)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51377 in Value.
 have T51292:=DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto).
 rewrite ?T51292 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51378%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51352:Store.acc 51352%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(if is_zero(Store.acc 51363%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51367%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 51368%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,68)51352%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51363:=actual_type view 51363%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51363 in Value.
 have T51368:=actual_type view 51368%num(Fuint 3)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51368 in Value.
 have T51367:=actual_type view 51367%num(Fuint 3)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51367 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51363%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51338:Store.acc 51338%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(if is_zero(Store.acc 51345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51352%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 51353%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,77)51338%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51345:=actual_type view 51345%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51345 in Value.
 have T51353:=actual_type view 51353%num(Fuint 3)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51353 in Value.
 have T51352:=actual_type view 51352%num(Fuint 3)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51352 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_51291:Store.acc 51291%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(if is_zero(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 51338%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,86)51291%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T51334:=actual_type view 51334%num(Fuint 1)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51334 in Value.
 have T51338:=actual_type view 51338%num(Fuint 3)ltac:(cbn[fields List.In];tauto).
 rewrite ?T51338 in Value.
 have T51292:=DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto).
 rewrite ?T51292 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma fire_zero:
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 51442%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 51440%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 51411%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 51408%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 51388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 51387%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>NoFire.
 have Reverse:(lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=false by rewrite andbC NoFire.
 rewrite value_51442 value_51440 value_51411 value_51408 value_51388 value_51387
 !UIntForwardingFacts.UIntForwardingFacts.fit_one_head !UIntForwardingFacts.UIntForwardingFacts.head_andB !Reverse.
 repeat split;reflexivity.
Qed.
Lemma band_false word:firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB[::false]word)=[::false].
Proof. rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB. reflexivity. Qed.
Lemma disabled_updates:
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 51436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 51402%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 51441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 51409%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>NoFire. have[Z0[Z1[Z2[Z3[Z4 Z5]]]]]:=fire_zero NoFire.
 rewrite value_51436 value_51402 value_51441 value_51409 Z0 Z1 Z2 Z3 !band_false.
 repeat split;reflexivity.
Qed.
Theorem nofire_offset:
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 51291%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>NoFire. have[_[_[_[_[Z4 _]]]]]:=fire_zero NoFire.
 have[U0[U1 _]]:=disabled_updates NoFire.
 rewrite value_51291 value_51338 value_51353 value_51352 value_51368 value_51367 value_51377 U0 U1 Z4.
 have Zero:is_zero[::false]=true by reflexivity. rewrite !Zero.
 repeat match goal with |-context[is_zero ?v]=>case:(is_zero v)end;
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;reflexivity.
Qed.
Theorem nofire_extra_predecessor:
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 2 1.
Proof.
 move=>NoFire. have[_[_[_[_[Z4 Z5]]]]]:=fire_zero NoFire.
 have[U0[U1[U2 U3]]]:=disabled_updates NoFire.
 rewrite value_51293 value_51339 value_51355 value_51423 value_51434 value_51437
 value_51354 value_51370 value_51395 value_51399 value_51403 value_51369 value_51380 value_51379 value_51385 U0 U1 U2 U3 Z4 Z5.
 have Zero:is_zero[::false]=true by reflexivity. rewrite !Zero.
 repeat match goal with |-context[is_zero ?v]=>case:(is_zero v)end;
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;try discriminate;intro Same;exact Same.
Qed.
End Actual.
Print Assumptions nofire_extra_predecessor.
End IBFExtraTwoInverseControl.
