From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUMultiplierBusyRegister MDUMultiplierBusyBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone LoExpressionFacts RFWriteCone X0ConnectionEquations.
Module MDUMultiplierBusyControl.
Definition fields:seq(VarOrder.T*fgtyp):=[::(44402%num,Fuint 1);(44412%num,Fuint 1);(44403%num,Fuint 1);(44422%num,Fuint 1)].
Definition checked_types:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Lemma busy_initial:TE.vtyp 44889%num(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma busy_frame:all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside 44889%num)lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result lo_module_0_stmts LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.pending.
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=types_certificate. unfold checked_types in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Ltac member:=apply MDUMultiplierBusyBindings.MDUMultiplierBusyBindings.pending;cbn[MDUMultiplierBusyBindings.MDUMultiplierBusyBindings.statements List.In];tauto.
Ltac typ:=apply field_type;cbn[fields List.In];tauto.
Theorem boolean_control {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(busy valid complete resetting:bool):
 Store.acc 44889%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::busy] ->
 Store.acc 44402%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::valid] ->
 Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::complete] ->
 Store.acc 44403%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::resetting] ->
 Store.acc 44889%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::~~resetting && ~~complete &&(valid||busy)] /\
 Store.acc 44422%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~busy].
Proof.
 move=>Busy Valid Complete Reset.
 have TBusy:=ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view 44889%num(Fuint 1)busy_initial busy_frame.
 have TValid:TE.vtyp 44402%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have TComplete:TE.vtyp 44412%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have[T44905 E44905]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44905%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44905%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44889%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44905. try rewrite TBusy in T44905.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E44905.
 cbn[LoFirrtl.type_of_fexpr]in E44905. rewrite TBusy Busy in E44905.
 have V44905:Store.acc 44905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~busy].
 { rewrite E44905. by destruct busy,valid,complete,resetting. }
 have[T44904 E44904]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44904%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44904%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44402%num)(@Eref VarOrder.T 44905%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44904. try rewrite TValid T44905 in T44904.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E44904.
 cbn[LoFirrtl.type_of_fexpr]in E44904. rewrite TValid T44905 Valid V44905 in E44904.
 have V44904:Store.acc 44904%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::valid&& ~~busy].
 { rewrite E44904. by destruct busy,valid,complete,resetting. }
 have[T44903 E44903]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44903%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44903%num(@Emux VarOrder.T(@Eref VarOrder.T 44904%num)(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 44889%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44903. try rewrite TBusy in T44903.
 rewrite RFWriteCone.RFWriteCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E44903.
 cbn[LoFirrtl.type_of_fexpr]in E44903. rewrite TBusy V44904 Busy in E44903.
 have V44903:Store.acc 44903%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::valid||busy].
 { rewrite E44903. by destruct busy,valid,complete,resetting. }
 have[T44888 E44888]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44888%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44888%num(@Emux VarOrder.T(@Eref VarOrder.T 44412%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 44903%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44888. try rewrite T44903 in T44888.
 rewrite RFWriteCone.RFWriteCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E44888.
 cbn[LoFirrtl.type_of_fexpr]in E44888. rewrite T44903 Complete V44903 in E44888.
 have V44888:Store.acc 44888%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~complete&&(valid||busy)].
 { rewrite E44888. by destruct busy,valid,complete,resetting. }
 have[T44902 E44902]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44902%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44902%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44889%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44902. try rewrite TBusy in T44902.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E44902.
 cbn[LoFirrtl.type_of_fexpr]in E44902. rewrite TBusy Busy in E44902.
 have V44902:Store.acc 44902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~busy].
 { rewrite E44902. by destruct busy,valid,complete,resetting. }
 split.
 - rewrite(MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.actual_next view).
   unfold MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.driver_body.
   rewrite RFWriteCone.RFWriteCone.value_mux.
   cbn[LoFirrtl.type_of_fexpr]. rewrite T44888 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Reset V44888.
   by destruct busy,valid,complete,resetting.
 - have Ready:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44422%num 44902%num 1 ltac:(member)ltac:(typ).
   rewrite Ready V44902. by destruct busy.
Qed.
Print Assumptions boolean_control.
End MDUMultiplierBusyControl.
