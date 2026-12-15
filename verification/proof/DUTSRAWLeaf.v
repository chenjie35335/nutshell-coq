From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates NutCoreModel DUTAdd64Cone LoExpressionFacts.
From NutProof Require DUTSRAWLocalFacts DUTSLL64Bindings SignedShift64Facts ReferenceImmediateMuxSemantics SRAWArithmeticFacts Word32SignExtensionDirectCone Word32SignExtensionFacts.
Module DUTSRAWLeaf.






Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTSLL64Bindings.DUTSLL64Bindings.pending;cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id expr:
 List.In(@Snode VarOrder.T id expr)NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(@Snode VarOrder.T id expr).
Proof. move=>M. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(NutProof.DUTSLL64Bindings.DUTSLL64Bindings.pending _ M)). Qed.
Lemma type_extra {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In id [::45853%num;45850%num] ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Equations]:=NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.type_facts view.
 exact(checked_type_targets_sound NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_frontier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes [::45853%num;45850%num](Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl id Member).
Qed.
Theorem actual_leaf {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 45 ->
 Store.acc 45819%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=SRAWArithmeticFacts.SRAWArithmeticFacts.unword(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have C54:=NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.control_value view NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.SrawOp 45854%num false Selected ltac:(cbn[NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.control_fields List.In];tauto).
 have C51:=NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.control_value view NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.SrawOp 45851%num true Selected ltac:(cbn[NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.control_fields List.In];tauto).
 have C48:=NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.control_value view NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.SrawOp 45848%num true Selected ltac:(cbn[NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.control_fields List.In];tauto).
 have LT:=NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.type64 view 41619%num ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets64 List.In];tauto).
 have RT:=NutProof.DUTSRAWLocalFacts.DUTSRAWLocalFacts.type64 view 41618%num ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets64 List.In];tauto).
 have E0:=equation view 45852%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (41619%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E1:=equation view 45849%num (@Emux VarOrder.T (@Eref VarOrder.T (45854%num)) (@Eref VarOrder.T (45853%num)) (@Eref VarOrder.T (45852%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E2:=equation view 45844%num (@Emux VarOrder.T (@Eref VarOrder.T (45851%num)) (@Eref VarOrder.T (45850%num)) (@Eref VarOrder.T (45849%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E3:=equation view 45847%num (@Eprim_unop VarOrder.T (Uextr 4 0) (@Eref VarOrder.T (41618%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E4:=equation view 45846%num (@Eprim_unop VarOrder.T (Uextr 5 0) (@Eref VarOrder.T (41618%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E5:=equation view 45842%num (@Emux VarOrder.T (@Eref VarOrder.T (45848%num)) (@Eref VarOrder.T (45847%num)) (@Eref VarOrder.T (45846%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E6:=equation view 45843%num (@Ecast VarOrder.T AsSInt (@Eref VarOrder.T (45844%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E7:=equation view 45841%num (@Eprim_binop VarOrder.T Bdshr (@Eref VarOrder.T (45843%num)) (@Eref VarOrder.T (45842%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E8:=equation view 45819%num (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T (45841%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E7 Logic.eq_refl.
 have[T8 V8]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E8 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite ?LT in T0,V0.
 change(Store.acc 45852%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 have T53:=type_extra view 45853%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V1. cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T53 T0 in T1,V1.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C54 in V1. cbn -[LoCircuit.LoCircuit.fit zext]in V1. rewrite zext0 V0 dut_fit_uint_low low_low in V1;last reflexivity.
 have T50:=type_extra view 45850%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T50 T1 in T2,V2.
 have LowNode:=equation view 45855%num(@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 41619%num))ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have[LowType LowValue]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ LowNode Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in LowType.
 change(Store.acc 45855%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in LowValue.
 have LowWidth:size(Store.acc 45855%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite LowValue dut_fit_uint_low size_low.
 have[_ Word]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)45855%num 45858%num 45857%num 45856%num 45850%num LowType LowWidth
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,120)45858%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,121)45857%num _ Logic.eq_refl Logic.eq_refl)
 (equation view 45856%num(@Emux VarOrder.T(@Eref VarOrder.T 45857%num)(@Econst VarOrder.T(Fuint 32)(ones 32))(@Econst VarOrder.T(Fuint 32)(zeros 32))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto))
 (equation view 45850%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 45856%num)(@Eref VarOrder.T 45855%num)) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto)).
 rewrite LowValue Extract dut_fit_uint_low(low_low _ (leqnn 32)) /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(low_low _ (leqnn 32))in Word.
 have WordWidth:size(sext 32(low 32(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=64 by rewrite size_sext size_low.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C51 in V2. cbn -[LoCircuit.LoCircuit.fit zext]in V2.
 rewrite zext0 Word(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ WordWidth)in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3,T4,V4. rewrite ?RT in T3,V3,T4,V4.
 change(Store.acc 45846%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V4.
 rewrite Extract dut_fit_uint_low low_low in V4;last reflexivity.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 T4 in T5,V5.
 change(Store.acc 45847%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 rewrite Extract dut_fit_uint_low(low_low _ (leqnn 5))in V3.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C48 in V5. cbn -[LoCircuit.LoCircuit.fit zext]in V5. rewrite ?zext0 V3 in V5.
 have ShWidth:size(zext 1(low 5(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=6 by rewrite size_zext size_low.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 6 _ ShWidth)in V5.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T2 in T6,V6.
 change(Store.acc 45843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 45844%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V6.
 rewrite V2(NutProof.SignedShift64Facts.SignedShift64Facts.fit_signed64 _ WordWidth)in V6.
 rewrite LoExpressionFacts.value_binary in V7. cbn[LoFirrtl.type_of_fexpr]in T7,V7. rewrite T6 T5 in T7,V7.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V6 V5 in V7.
 have ShiftWidth:size(LoFirrtl.ebinop_op Bdshr(Fsint 64)(Fuint 6)(sext 32(low 32(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))(zext 1(low 5(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))))=64 by rewrite /LoFirrtl.ebinop_op size_sarB size_sext size_low.
 rewrite(NutProof.SignedShift64Facts.SignedShift64Facts.fit_signed64 _ ShiftWidth)in V7.
 cbn[LoFirrtl.type_of_fexpr]in V8. rewrite T7 in V8.
 change(Store.acc 45819%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 45841%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V8.
 rewrite V8 V7 dut_fit_uint_low;try reflexivity.
 all:repeat constructor.
Qed.


End DUTSRAWLeaf.
