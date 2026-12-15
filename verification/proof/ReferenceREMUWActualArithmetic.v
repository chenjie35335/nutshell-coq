From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion MUL64Arithmetic.
From NutProof Require ReferenceREMUWActualBindings ReferenceRFIndexedRead ReferenceRFStandardSourceLeaves Word32SignExtensionDirectCone.
Module ReferenceREMUWActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.ReferenceREMUWActualBindings.ReferenceREMUWActualBindings.statements ->nth (@Sskip VarOrder.T) NutProof.ReferenceREMUWActualBindings.ReferenceREMUWActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ReferenceREMUWActualBindings.ReferenceREMUWActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.ReferenceREMUWActualBindings.ReferenceREMUWActualBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceREMUWActualBindings.ReferenceREMUWActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceREMUWActualBindings.ReferenceREMUWActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition core left right:=if low 32 right==zeros 32 then low 32 left else low 32(uremB (low 32 left)(low 32 right)).
Definition calculate left right:=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(core left right).
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 22455%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_43889 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_43890 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_43891 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_43892 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_43893 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_43894 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_43895 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_43896 Logic.eq_refl Logic.eq_refl.
 have E8:=equation view 8 lo_module_0_stmt_43897 Logic.eq_refl Logic.eq_refl.
 have E9:=equation view 9 lo_module_0_stmt_43898 Logic.eq_refl Logic.eq_refl.
 have E10:=equation view 10 lo_module_0_stmt_43899 Logic.eq_refl Logic.eq_refl.
 have E11:=equation view 11 lo_module_0_stmt_43900 Logic.eq_refl Logic.eq_refl.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[FinalType FinalValue]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E11 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 22467%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1.
 change(Store.acc 22462%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 22467%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 22465%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3.
 change(Store.acc 22464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 22465%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 22461%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(low 32(uremB (Store.acc 22462%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))))in V4.
 rewrite LoExpressionFacts.value_binary in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 in T5,V5.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V5.
 have Width:size(Store.acc 22464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite V3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 22463%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 22464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(zeros 32)))in V5.
 cbn[LoFirrtl.binop_bcmp]in V5. rewrite Width ?size_zeros ?maxnn ?subnn ?zext0 in V5.
 change(Store.acc 22463%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::Store.acc 22464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 32])in V5.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit] by move=>bit;destruct bit;reflexivity.
 rewrite FitBit in V5.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T1 T4 in T6,V6.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in V6.
 change(Store.acc 22457%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(if ~~is_zero(Store.acc 22463%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22462%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 22461%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V6.
 have CoreWidth:size(Store.acc 22457%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ExtendedType ExtendedValue]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)22457%num 22460%num 22459%num 22458%num 22456%num T6 CoreWidth E7 E8 E9 E10.
 cbn[LoFirrtl.type_of_fexpr]in FinalValue. rewrite ExtendedType in FinalValue.
 change(Store.acc 22455%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22456%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in FinalValue.
 rewrite FinalValue ExtendedValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low Word32SignExtensionFacts.Word32SignExtensionFacts.low64.
 have Core:Store.acc 22457%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=core(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite V6 V5 V4 V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
   rewrite -!(@low_as_extract 32 _ Logic.eq_refl) !(low_low _ (Logic.eq_refl true:32<=64)) !low_low /core.
   case Match:(low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==zeros 32);cbn[is_zero];rewrite ?low_low;reflexivity. all: reflexivity. }
 by rewrite Core.
Qed.
Print Assumptions actual_value.
End ReferenceREMUWActualArithmetic.
