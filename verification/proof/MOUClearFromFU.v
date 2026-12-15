From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts OriginalX0Assertion.
From NutProof Require EXNormalALUValid DUTBitwiseFunctionSelection ALUPredictionAgreement ReferenceImmediateMuxSemantics DUTTrapRedirect EXValidBindings EXValidFields EffectiveWriteIntent.
Module MOUClearFromFU.






Definition fields:seq(VarOrder.T*fgtyp):=[::(41418%num,Fuint 1)].
Lemma initial:all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frames:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma not_register:~~(41418%num\in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.reg_ids.
Lemma port_pending:List.In(@Sfcnct VarOrder.T 41418%num(@Eref VarOrder.T 41417%num))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 unfold LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(172,44)Logic.eq_refl).
 - exact not_register.
Qed.
Local Opaque LoCircuit.LoCircuit.pending.
Theorem actual_clear {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)<>from_nat 3 4 ->
 Store.acc 41765%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Width Not4.
 have FUType:=EXNormalALUValid.EXNormalALUValid.field_type view 7967%num(Fuint 3)ltac:(cbn[EXNormalALUValid.EXNormalALUValid.fields List.In];tauto).
 have ValidType:=EXNormalALUValid.EXNormalALUValid.field_type view 8009%num(Fuint 1)ltac:(cbn[EXNormalALUValid.EXNormalALUValid.fields List.In];tauto).
 have E11:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(169,15)41811%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 7967%num)(@Econst VarOrder.T(Fuint 3)(from_nat 3 4)))Logic.eq_refl Logic.eq_refl.
 have Compare:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.equal_right_node choices phase[::] _ _ 41811%num 7967%num 3(from_nat 3 4)Logic.eq_refl Width FUType E11.
 have NE:(Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 3 4)=false by apply/eqP;exact Not4.
 rewrite NE in Compare.
 have[T11 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E11 Logic.eq_refl.
 change(TE.vtyp 41811%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T11.
 have[b Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 8009%num 7680%num ltac:(apply EXValidBindings.EXValidBindings.control_equation_pending;cbn[EXValidBindings.EXValidBindings.control_equation_statements List.In];tauto)ValidType.
 have E10:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(169,16)41810%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41811%num)(@Eref VarOrder.T 8009%num))Logic.eq_refl Logic.eq_refl.
 have[T10 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E10 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T10. rewrite T11 ValidType in T10.
 have Off10:=ALUPredictionAgreement.ALUPredictionAgreement.band view 41810%num 41811%num 8009%num false b(169,16)Logic.eq_refl Logic.eq_refl T11 ValidType Compare Valid.
 have E09:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(169,17)41809%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 7951%num)(@Econst VarOrder.T(Fuint 1)[::false]))Logic.eq_refl Logic.eq_refl.
 have[T09 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E09 Logic.eq_refl.
 change(TE.vtyp 41809%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T09.
 have[c Flush]:=ALUPredictionAgreement.ALUPredictionAgreement.bit view 41809%num _ (169,17)Logic.eq_refl Logic.eq_refl T09.
 have E04:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(169,18)41704%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41810%num)(@Eref VarOrder.T 41809%num))Logic.eq_refl Logic.eq_refl.
 have[T04 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E04 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T04. rewrite T10 T09 in T04.
 have Off04:=ALUPredictionAgreement.ALUPredictionAgreement.band view 41704%num 41810%num 41809%num false c(169,18)Logic.eq_refl Logic.eq_refl T10 T09 Off10 Flush.
 have[_ Node]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(169,125)41417%num(@Eref VarOrder.T 41704%num)Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Off04 in Node.
 cbn[LoFirrtl.type_of_fexpr]in Node. rewrite T04 in Node.
 have Init:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial (or_introl Logic.eq_refl).
 have Frame:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frames (or_introl Logic.eq_refl).
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Init. move/eqP:Init=>Init.
 have PortType:=ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view 41418%num(Fuint 1)Init Frame.
 rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41765%num 41418%num 1 ltac:(apply DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending;cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In];tauto)(DUTTrapRedirect.DUTTrapRedirect.bit_type view 41765%num Logic.eq_refl))
 (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41418%num 41417%num 1 port_pending PortType)Node. reflexivity.
Qed.
End MOUClearFromFU.
Print Assumptions MOUClearFromFU.actual_clear.
