From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryOutValidHitNoFault DUTMemoryRequestPipelineFaultBindings DUTMemoryRequestPipelineFaultTypes DUTMemoryRequestPipelineControl DUTLSExecMisaligned BooleanNodeZero ActualRegisterLane ParameterizedRFTransitionCone MemoryQueueStateCarry.
Module DUTMemoryOutValidFaultChoice.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.member_pending;cbn[DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let T3643:TE.vtyp 3643%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wire_type;cbn[DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires List.In];tauto. Qed.
Let T3642:TE.vtyp 3642%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wire_type;cbn[DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires List.In];tauto. Qed.
Let T3622:TE.vtyp 3622%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wire_type;cbn[DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires List.In];tauto. Qed.
Let T3700:TE.vtyp 3700%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wire_type;cbn[DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires List.In];tauto. Qed.
Let T3715:TE.vtyp 3715%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wire_type;cbn[DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires List.In];tauto. Qed.
Let T4301:TE.vtyp 4301%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. Qed.
Let T4299:TE.vtyp 4299%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. Qed.
Let T4958:TE.vtyp 4958%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. Qed.
Let T4957:TE.vtyp 4957%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. Qed.
Let T4956:TE.vtyp 4956%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. Qed.
Let T4954:TE.vtyp 4954%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. Qed.
Let T4953:TE.vtyp 4953%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. Qed.
Let T4952:TE.vtyp 4952%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. Qed.
Let T4325:TE.vtyp 4325%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. Qed.
Lemma node_boolean sink body :
 TE.vtyp sink(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink body ->LoFormalExpr.LoFormalExpr.invalid_free body=true ->exists bit,Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Typ Node Free. have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink body Node Free.
 rewrite -Typed Typ in Value.
 have Width:size(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 exact(MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ Width).
Qed.
Lemma rejected_state_disables_valid :Store.acc 4955%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 4953%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Hit State.
 have N4952:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4952%num(@Emux VarOrder.T(@Eref VarOrder.T 4955%num)(@Eref VarOrder.T 4954%num)(@Eref VarOrder.T 4953%num))ltac:(member).
 have[_ E4952]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N4952 erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E4952. cbn[LoFirrtl.type_of_fexpr]in E4952. rewrite T4954 T4953 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Hit State in E4952.
 have Zero4952:Store.acc 4952%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact E4952.
 have N4325:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4325%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3622%num)(@Eref VarOrder.T 4952%num))ltac:(member).
 have Zero4325:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4325%num 3622%num 4952%num T3622 T4952(or_intror Zero4952)N4325.
 have Zero3700:Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3700 Zero4325.
 exact Zero3700.
Qed.
Lemma valid_needs_query:is_zero(Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Active. case Zero:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Input:Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 view)(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.fit_one_zero _ Zero).
 have N4325:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4325%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3622%num)(@Eref VarOrder.T 4952%num))ltac:(member).
 have Exec:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4325%num 3622%num 4952%num T3622 T4952(or_introl Input)N4325.
 have Output:Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3700 view)Exec.
 rewrite Output in Active. discriminate Active.
Qed.
Theorem valid_fault_choice :is_zero(Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 (Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) \/Store.acc 4953%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Active.
 have T4955:TE.vtyp 4955%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. }
 have N4955:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4955%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 4936%num)(@Eref VarOrder.T 4959%num))ltac:(member).
 have[hit Hit]:=node_boolean _ _ T4955 N4955 erefl.
 destruct hit.
 - left. exact(DUTMemoryOutValidHitNoFault.DUTMemoryOutValidHitNoFault.hit_valid_no_fault view Hit Active).
 - have N4953:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4953%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 4298%num)(@Econst VarOrder.T(Fuint 3)[::false;false;true]))ltac:(member).
   have[state State]:=node_boolean _ _ T4953 N4953 erefl. destruct state;first by right.
   have Disabled:=rejected_state_disables_valid Hit State. rewrite Disabled in Active. discriminate Active.
Qed.
End Actual.
Print Assumptions valid_fault_choice.
End DUTMemoryOutValidFaultChoice.
