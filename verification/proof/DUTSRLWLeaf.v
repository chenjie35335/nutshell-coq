From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates NutCoreModel DUTAdd64Cone LoExpressionFacts.
From NutProof Require DUTSRLWLocalFacts DUTSLL64Bindings SRLWArithmeticFacts.
Module DUTSRLWLeaf.




Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTSLL64Bindings.DUTSLL64Bindings.pending;cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id expr:
 List.In(@Snode VarOrder.T id expr)NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(@Snode VarOrder.T id expr).
Proof. move=>M. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(NutProof.DUTSLL64Bindings.DUTSLL64Bindings.pending _ M)). Qed.
Lemma type_extra {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In id [::45853%num;45850%num] ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Equations]:=NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.type_facts view.
 exact(checked_type_targets_sound NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_frontier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes [::45853%num;45850%num](Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl id Member).
Qed.
Theorem actual_leaf {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 37 ->
 Store.acc 45829%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=SRLWArithmeticFacts.SRLWArithmeticFacts.unword(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have C54:=NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.control_value view NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.SrlwOp 45854%num true Selected ltac:(cbn[NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.control_fields List.In];tauto).
 have C51:=NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.control_value view NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.SrlwOp 45851%num false Selected ltac:(cbn[NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.control_fields List.In];tauto).
 have C48:=NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.control_value view NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.SrlwOp 45848%num true Selected ltac:(cbn[NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.control_fields List.In];tauto).
 have LT:=NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.type64 view 41619%num ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets64 List.In];tauto).
 have RT:=NutProof.DUTSRLWLocalFacts.DUTSRLWLocalFacts.type64 view 41618%num ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets64 List.In];tauto).
 have E0:=equation view 45852%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (41619%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E1:=equation view 45849%num (@Emux VarOrder.T (@Eref VarOrder.T (45854%num)) (@Eref VarOrder.T (45853%num)) (@Eref VarOrder.T (45852%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E2:=equation view 45844%num (@Emux VarOrder.T (@Eref VarOrder.T (45851%num)) (@Eref VarOrder.T (45850%num)) (@Eref VarOrder.T (45849%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E3:=equation view 45847%num (@Eprim_unop VarOrder.T (Uextr 4 0) (@Eref VarOrder.T (41618%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E4:=equation view 45846%num (@Eprim_unop VarOrder.T (Uextr 5 0) (@Eref VarOrder.T (41618%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E5:=equation view 45842%num (@Emux VarOrder.T (@Eref VarOrder.T (45848%num)) (@Eref VarOrder.T (45847%num)) (@Eref VarOrder.T (45846%num))) ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have E6:=equation view 45829%num (@Eprim_binop VarOrder.T Bdshr (@Eref VarOrder.T 45844%num)(@Eref VarOrder.T 45842%num))ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite ?LT in T0,V0.
 change(Store.acc 45852%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 have T53:=type_extra view 45853%num ltac:(cbn[List.In];tauto).
 have ZLow:=equation view 45859%num(@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 41619%num))ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have[ZType ZValue]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ ZLow Logic.eq_refl.
 change(Store.acc 45859%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in ZValue.
 rewrite Extract dut_fit_uint_low(low_low _ (leqnn 32))in ZValue.
 have ZCat:=equation view 45853%num(@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 32)(zeros 32))(@Eref VarOrder.T 45859%num))ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto).
 have[_ ZSource]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ ZCat Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in ZType.
 rewrite LoExpressionFacts.value_binary in ZSource. cbn[LoFirrtl.type_of_fexpr]in ZSource. rewrite ZType in ZSource.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ZValue in ZSource.
 have ZWidth:size(zext 32(low 32(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=64 by rewrite size_zext size_low.
 change(Store.acc 45853%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(low 32(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))))in ZSource.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ ZWidth)in ZSource.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V1. cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T53 T0 in T1,V1.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C54 in V1. cbn -[LoCircuit.LoCircuit.fit zext]in V1. rewrite ?zext0 ZSource in V1.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ ZWidth)in V1.
 have T50:=type_extra view 45850%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T50 T1 in T2,V2.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C51 in V2. cbn -[LoCircuit.LoCircuit.fit zext]in V2. rewrite zext0 V1(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ ZWidth)in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3,T4,V4. rewrite ?RT in T3,V3,T4,V4.
 change(Store.acc 45846%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V4.
 rewrite Extract dut_fit_uint_low low_low in V4;last reflexivity.
 change(Store.acc 45847%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 rewrite Extract dut_fit_uint_low low_low in V3;last reflexivity.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 T4 in T5,V5.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C48 in V5. cbn -[LoCircuit.LoCircuit.fit zext]in V5. rewrite ?zext0 V3 in V5.
 have ShWidth:size(zext 1(low 5(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=6 by rewrite size_zext size_low.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 6 _ ShWidth)in V5.
 rewrite LoExpressionFacts.value_binary in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T2 T5 in T6,V6.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V2 V5 in V6.
 rewrite V6 dut_fit_uint_low. reflexivity.
Qed.

End DUTSRLWLeaf.
