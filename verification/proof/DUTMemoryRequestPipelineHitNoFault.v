From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineFaultBindings DUTMemoryRequestPipelineFaultTypes DUTMemoryRequestPipelineControl DUTLSExecMisaligned BooleanNodeZero ActualRegisterLane ParameterizedRFTransitionCone MemoryQueueStateCarry.
Module DUTMemoryRequestPipelineHitNoFault.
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
Theorem hit_fault_disables_output :Store.acc 4955%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 (Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Hit Fault.
 have N4958:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4958%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 3643%num)(@Eref VarOrder.T 3642%num))ltac:(member).
 have One4958:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4958%num 3643%num 3642%num T3643 T3642 Fault N4958.
 have N4957:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4957%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 4958%num)(@Eref VarOrder.T 4301%num))ltac:(member).
 have One4957:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4957%num 4958%num 4301%num T4958 T4301 (or_introl One4958) N4957.
 have N4956:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4956%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 4957%num)(@Eref VarOrder.T 4299%num))ltac:(member).
 have One4956:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4956%num 4957%num 4299%num T4957 T4299 (or_introl One4957) N4956.
 have N4954:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4954%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 4956%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have Zero4954:=DUTLSExecMisaligned.DUTLSExecMisaligned.eq_false_of_true choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4954%num 4956%num T4956 One4956 N4954.
 have N4952:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4952%num(@Emux VarOrder.T(@Eref VarOrder.T 4955%num)(@Eref VarOrder.T 4954%num)(@Eref VarOrder.T 4953%num))ltac:(member).
 have[_ E4952]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N4952 erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E4952. cbn[LoFirrtl.type_of_fexpr]in E4952. rewrite T4954 T4953 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Hit Zero4954 in E4952.
 have Zero4952:Store.acc 4952%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact E4952.
 have N4325:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4325%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3622%num)(@Eref VarOrder.T 4952%num))ltac:(member).
 have Zero4325:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4325%num 3622%num 4952%num T3622 T4952(or_intror Zero4952)N4325.
 have Zero3700:Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3700 Zero4325.
 have N3724:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3724%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3700%num)(@Eref VarOrder.T 3715%num))ltac:(member).
 exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3724%num 3700%num 3715%num T3700 T3715(or_introl Zero3700)N3724).
Qed.
Theorem hit_capture_no_fault :Store.acc 4955%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Hit Capture.
 have Alias3643:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3643%num 4302%num 1 ltac:(member)T3643.
 have Width3643:size(Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias3643 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[bit3643 Word3643]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ Width3643.
 have Alias3642:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3642%num 4300%num 1 ltac:(member)T3642.
 have Width3642:size(Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias3642 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[bit3642 Word3642]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ Width3642.
 split.
 - destruct bit3643;last exact Word3643. have Disabled:=hit_fault_disables_output Hit(or_introl Word3643). rewrite Disabled in Capture. discriminate Capture.
 - destruct bit3642;last exact Word3642. have Disabled:=hit_fault_disables_output Hit(or_intror Word3642). rewrite Disabled in Capture. discriminate Capture.
Qed.
End Actual.
Print Assumptions hit_fault_disables_output.
Print Assumptions hit_capture_no_fault.
End DUTMemoryRequestPipelineHitNoFault.
