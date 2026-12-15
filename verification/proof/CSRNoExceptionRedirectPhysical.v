From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CSRNoExceptionSystemFlags CSRNoExceptionRedirectControl CSRSretSelectionGates CSRSretSelectionBindings MscratchWritePrivilegeSignal ALUNormalResolvedPriority DUTTrapRedirect DUTTrapRedirectBindings ReferenceImmediateMuxSemantics.
Module CSRNoExceptionRedirectPhysical.









Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending;cbn[NutProof.DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_clear br priv:
 List.In priv[::0;1;3] ->
 Store.acc 43683%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=(if br then from_N 12 1 else from_N 12 0) ->
 Store.acc 41960%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 priv ->
 Store.acc 41543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 42038%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 41764%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Kind Address Priv Port NoRaise NoTrap.
 have[Break[CallM[CallS CallU]]]:=CSRNoExceptionSystemFlags.CSRNoExceptionSystemFlags.actual_zero view NoRaise.

 have[TAddress _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(149,48) _ _ (erefl _)(erefl true))Logic.eq_refl.
 change(TE.vtyp 43683%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12)in TAddress.
 have TPriv:=MscratchWritePrivilegeSignal.MscratchWritePrivilegeSignal.mode_type view.
 have TConfig:=CSRSretSelectionGates.CSRSretSelectionGates.field_type view 41494%num(Fuint 1)ltac:(cbn[CSRSretSelectionBindings.CSRSretSelectionBindings.fields List.In];tauto).
 have Config:Store.acc 41494%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { have[word[Value Conn]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41494%num(@Econst VarOrder.T(Fuint 1)[::false])ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;cbn[CSRSretSelectionBindings.CSRSretSelectionBindings.statements List.In];tauto).
   change(Some[::false]=Some word)in Value. have Word:=Some_inj Value. rewrite -Word in Conn.
   change(Store.acc 41494%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(TE.vtyp 41494%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))[::false])in Conn. by rewrite TConfig in Conn. }
 have TPort:=CSRSretSelectionGates.CSRSretSelectionGates.field_type view 41543%num(Fuint 1)ltac:(cbn[CSRSretSelectionBindings.CSRSretSelectionBindings.fields List.In];tauto).
 have[T98 Value98]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(153,125) _ _ (erefl _)(erefl true))Logic.eq_refl.
 have[T94 Value94]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(154,2) _ _ (erefl _)(erefl true))Logic.eq_refl.
 have[T45 Value45]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(157,93) _ _ (erefl _)(erefl true))Logic.eq_refl.
 change(TE.vtyp 43698%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T98.
 change(TE.vtyp 43694%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T94.
 change(TE.vtyp 43245%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T45.
 have[guard Guard]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 43245%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 41539%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member)T45.
 have Guard98:Store.acc 43698%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::guard] by rewrite Value98 -Value45.
 have Guard94:Store.acc 43694%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::guard] by rewrite Value94 -Value45.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.CSRNoExceptionRedirectControl.CSRNoExceptionRedirectControl.front br priv true guard).
 { unfold NutProof.CSRNoExceptionRedirectControl.CSRNoExceptionRedirectControl.front. repeat constructor;assumption. }
 have Raw:=NutProof.CSRNoExceptionRedirectControl.CSRNoExceptionRedirectControl.actual_clear view br priv true guard Kind Front Break CallM CallS CallU.
 have[_ Compare]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(153,98) _ _ (erefl _)(erefl true))Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare. rewrite TAddress Address in Compare.
 have ClearCompare:is_zero(Store.acc 43723%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Compare;destruct br.
 have ClearWrite:=NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43136%num 43723%num 43314%num ltac:(member)ClearCompare.
 have ClearReturn:is_zero(Store.acc 43244%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Raw.
 have First:=ALUNormalResolvedPriority.ALUNormalResolvedPriority.bor_clear view 43243%num 43244%num 42680%num
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43243%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 43244%num)(@Eref VarOrder.T 42680%num))ltac:(member))
 (NutProof.DUTTrapRedirect.DUTTrapRedirect.bit_type view 43244%num(erefl true))(NutProof.DUTTrapRedirect.DUTTrapRedirect.bit_type view 42680%num(erefl true))ClearReturn NoTrap.
 have Second:=ALUNormalResolvedPriority.ALUNormalResolvedPriority.bor_clear view 42044%num 43243%num 43136%num
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42044%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 43243%num)(@Eref VarOrder.T 43136%num))ltac:(member))
 (NutProof.DUTTrapRedirect.DUTTrapRedirect.bit_type view 43243%num(erefl true))(NutProof.DUTTrapRedirect.DUTTrapRedirect.bit_type view 43136%num(erefl true))First ClearWrite.
 exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41764%num 42044%num Second(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41764%num(@Eref VarOrder.T 42044%num)ltac:(member))).
Qed.
End Actual.
Print Assumptions actual_clear.
End CSRNoExceptionRedirectPhysical.
