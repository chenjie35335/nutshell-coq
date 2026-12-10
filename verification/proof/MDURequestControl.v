From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone LoExpressionFacts MDURequestControlBindings.
Module MDURequestControl.
Definition fields:seq(VarOrder.T*fgtyp):=[::(7967%num,Fuint 3);(8009%num,Fuint 1);(7951%num,Fuint 1);(41551%num,Fuint 1);(41546%num,Fuint 1);(44412%num,Fuint 1)].
Definition checked_types:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=types_certificate. unfold checked_types in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Ltac member:=apply MDURequestControlBindings.MDURequestControlBindings.pending;cbn[MDURequestControlBindings.MDURequestControlBindings.statements List.In];tauto.
Ltac typ:=apply field_type;cbn[fields List.In];tauto.
Theorem fu2_input_valid {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(live flush:bool):
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 ->
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::live] ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::flush] ->
 Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::live&& ~~flush].
Proof.
 move=>FU Live Flush.
 have TFU:TE.vtyp 7967%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have TLive:TE.vtyp 8009%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have TFlush:TE.vtyp 7951%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have[T41817 E41817]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 41817%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41817%num(@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 7967%num) (@Econst VarOrder.T(Fuint 2)[::false;true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41817. try rewrite TFU in T41817.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E41817.
 cbn[LoFirrtl.type_of_fexpr]in E41817. rewrite TFU FU in E41817.
 have V41817:Store.acc 41817%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite E41817. by destruct live;destruct flush. }
 have[T41816 E41816]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 41816%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41816%num(@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 41817%num) (@Eref VarOrder.T 8009%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41816. try rewrite T41817 TLive in T41816.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E41816.
 cbn[LoFirrtl.type_of_fexpr]in E41816. rewrite T41817 TLive V41817 Live in E41816.
 have V41816:Store.acc 41816%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::live].
 { rewrite E41816. by destruct live;destruct flush. }
 have[T41815 E41815]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 41815%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41815%num(@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 7951%num) (@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41815. try rewrite TFlush in T41815.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E41815.
 cbn[LoFirrtl.type_of_fexpr]in E41815. rewrite TFlush Flush in E41815.
 have V41815:Store.acc 41815%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~flush].
 { rewrite E41815. by destruct live;destruct flush. }
 have[T41705 E41705]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 41705%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41705%num(@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 41816%num) (@Eref VarOrder.T 41815%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41705. try rewrite T41816 T41815 in T41705.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E41705.
 cbn[LoFirrtl.type_of_fexpr]in E41705. rewrite T41816 T41815 V41816 V41815 in E41705.
 have V41705:Store.acc 41705%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::live&& ~~flush].
 { rewrite E41705. by destruct live;destruct flush. }
 have[T50 E50]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 41550%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41550%num(@Eref VarOrder.T 41705%num)ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in E50. rewrite T41705 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V41705 in E50.
 have Port:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41551%num 41550%num 1 ltac:(member)ltac:(typ).
 rewrite Port E50. by destruct live;destruct flush.
Qed.
Theorem out_ready {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41546%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 have[word[Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41546%num(@Econst VarOrder.T(Fuint 1)[::true])ltac:(member).
 change(Some[::true]=Some word)in Value. have Same:=Some_inj Value.
 rewrite -Same (field_type view 41546%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in Sink. exact Sink.
Qed.
Theorem multiplier_valid_output {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44891%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44412%num 44891%num 1 ltac:(member)ltac:(typ)). Qed.
Print Assumptions fu2_input_valid.
Print Assumptions out_ready.
Print Assumptions multiplier_valid_output.
End MDURequestControl.
