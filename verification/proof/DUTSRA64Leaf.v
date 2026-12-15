From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates NutCoreModel DUTAdd64Cone LoExpressionFacts.
From NutProof Require DUTSRA64LocalFacts DUTSLL64Bindings ReferenceSRAActualArithmetic.
Module DUTSRA64Leaf.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTSLL64Bindings.DUTSLL64Bindings.pending;cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id expr:
 List.In(@Snode VarOrder.T id expr)NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(@Snode VarOrder.T id expr).
Proof. move=>M. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(NutProof.DUTSLL64Bindings.DUTSLL64Bindings.pending _ M)). Qed.
Lemma type_extra {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In id [::45853%num;45850%num] ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Equations]:=NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.type_facts view.
 exact(checked_type_targets_sound NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_frontier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes [::45853%num;45850%num](Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl id Member).
Qed.
Theorem actual_leaf {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 13 ->
 Store.acc 45819%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=ReferenceSRAActualArithmetic.ReferenceSRAActualArithmetic.calculate(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have C54:=NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.control_value view NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.SraOp 45854%num false Selected ltac:(cbn[NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.control_fields List.In];tauto).
 have C51:=NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.control_value view NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.SraOp 45851%num false Selected ltac:(cbn[NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.control_fields List.In];tauto).
 have C48:=NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.control_value view NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.SraOp 45848%num false Selected ltac:(cbn[NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.control_fields List.In];tauto).
 have LT:=NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.type64 view 41619%num ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets64 List.In];tauto).
 have RT:=NutProof.DUTSRA64LocalFacts.DUTSRA64LocalFacts.type64 view 41618%num ltac:(cbn[NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets64 List.In];tauto).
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
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C51 in V2. cbn -[LoCircuit.LoCircuit.fit zext]in V2. rewrite zext0 V1 dut_fit_uint_low low_low in V2;last reflexivity.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3,T4,V4. rewrite ?RT in T3,V3,T4,V4.
 change(Store.acc 45846%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V4.
 rewrite Extract dut_fit_uint_low low_low in V4;last reflexivity.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 T4 in T5,V5.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C48 in V5. cbn -[LoCircuit.LoCircuit.fit zext]in V5. rewrite zext0 V4 dut_fit_uint_low low_low in V5;last reflexivity.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T2 in T6,V6.
 change(Store.acc 45843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 45844%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V6.
 rewrite V2(NutProof.SignedShift64Facts.SignedShift64Facts.fit_signed64 _ (size_low _ _))in V6.
 rewrite LoExpressionFacts.value_binary in V7. cbn[LoFirrtl.type_of_fexpr]in T7,V7. rewrite T6 T5 in T7,V7.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V6 V5 in V7.
 change(Store.acc 45841%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(NutProof.SignedShift64Facts.SignedShift64Facts.native(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V7.
 rewrite NutProof.SignedShift64Facts.SignedShift64Facts.fit_native in V7.
 cbn[LoFirrtl.type_of_fexpr]in V8. rewrite T7 in V8.
 change(Store.acc 45819%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 45841%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V8.
 rewrite V8 V7 dut_fit_uint_low;try reflexivity.
 all:repeat constructor.
Qed.

Print Assumptions actual_leaf.
End DUTSRA64Leaf.
