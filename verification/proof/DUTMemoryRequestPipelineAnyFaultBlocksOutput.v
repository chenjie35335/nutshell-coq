From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineReturnValueBase DUTMemoryRequestPipelineFaultBindings DUTMemoryRequestPipelineFaultTypes DUTMemoryRequestPipelineControl DUTLSExecMisaligned BooleanNodeZero ActualRegisterLane ParameterizedRFTransitionCone MemoryQueueStateCarry.
Module DUTMemoryRequestPipelineAnyFaultBlocksOutput.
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
Theorem cached_any_fault_disables_output:Store.acc 4955%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->((Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) \/(Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]))->Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Hit Fault.
 have One4956:Store.acc 4956%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct Fault as[Fault|[Load|Store]].
   -
 have N4958:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4958%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 3643%num)(@Eref VarOrder.T 3642%num))ltac:(member).
 have One4958:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4958%num 3643%num 3642%num T3643 T3642 Fault N4958.
 have N4957:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4957%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 4958%num)(@Eref VarOrder.T 4301%num))ltac:(member).
 have One4957:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4957%num 4958%num 4301%num T4958 T4301 (or_introl One4958) N4957.
 have N4956:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4956%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 4957%num)(@Eref VarOrder.T 4299%num))ltac:(member).
 have One4956:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4956%num 4957%num 4299%num T4957 T4299 (or_introl One4957) N4956.
     exact One4956.
   -
     have N4957:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4957%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (4958%num)) (@Eref VarOrder.T (4301%num)))ltac:(member).
     have N4956:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4956%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (4957%num)) (@Eref VarOrder.T (4299%num)))ltac:(member).
     have One4957:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4957%num 4958%num 4301%num T4958 T4301(or_intror Load)N4957.
     exact(DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4956%num 4957%num 4299%num T4957 T4299(or_introl One4957)N4956).
   - have N4956:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4956%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (4957%num)) (@Eref VarOrder.T (4299%num)))ltac:(member).
     exact(DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4956%num 4957%num 4299%num T4957 T4299(or_intror Store)N4956). }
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
Let T5246:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5246 view.
Let T5245:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5245 view.
Let T5244:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5244 view.
Let T5243:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5243 view.
Let T5242:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5242 view.
Let T4947:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4947 view.
Let T4936:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view.
Let T4959:TE.vtyp 4959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. Qed.
Let N5246:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5246%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (4301%num)) (@Eref VarOrder.T (4299%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 156(erefl true)).
Let N5245:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5245%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (3643%num)) (@Eref VarOrder.T (3642%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 157(erefl true)).
Let N5244:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5244%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5246%num)) (@Eref VarOrder.T (5245%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 158(erefl true)).
Let N5242:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5242%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5244%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 159(erefl true)).
Let N4947:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4947%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5243%num)) (@Eref VarOrder.T (5242%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 160(erefl true)).
Theorem any_hit_fault_disables_output:Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->((Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) \/(Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]))->Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Hit Fault.
 have One5244:Store.acc 5244%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct Fault as[Current|Combined].
   - have One5245:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5245%num 3643%num 3642%num T3643 T3642 Current N5245.
     exact(DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5244%num 5246%num 5245%num T5246 T5245(or_intror One5245)N5244).
   - have One5246:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5246%num 4301%num 4299%num T4301 T4299 Combined N5246.
     exact(DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5244%num 5246%num 5245%num T5246 T5245(or_introl One5246)N5244). }
 have Zero5242:=DUTLSExecMisaligned.DUTLSExecMisaligned.eq_false_of_true choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5242%num 5244%num T5244 One5244 N5242.
 have Zero4947:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4947%num 5243%num 5242%num T5243 T5242(or_intror Zero5242)N4947.
 have N4959:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4959%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4947%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))ltac:(member).
 have[_ Value4959]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4959%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4947%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) N4959(erefl true).
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value4959.
 cbn[LoFirrtl.type_of_fexpr]in Value4959. rewrite T4947 Zero4947 in Value4959.
 have One4959:Store.acc 4959%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Value4959.
 have N4955:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4955%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (4959%num)))ltac:(member).
 have[_ Value4955]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4955%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (4959%num))) N4955(erefl true).
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value4955.
 cbn[LoFirrtl.type_of_fexpr]in Value4955. rewrite T4936 T4959 Hit One4959 in Value4955.
 have One4955:Store.acc 4955%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Value4955.
 exact(cached_any_fault_disables_output One4955 Fault).
Qed.
End Actual.
Print Assumptions any_hit_fault_disables_output.
End DUTMemoryRequestPipelineAnyFaultBlocksOutput.
