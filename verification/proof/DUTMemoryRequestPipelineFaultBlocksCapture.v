From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineQueryReadyBindings DUTMemoryRequestPipelineQueryReadyTypes BooleanNodeZero DUTLSExecMisaligned ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTMemoryRequestPipelineFaultBlocksCapture.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let T3643:TE.vtyp 3643%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wire_type;cbn[DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wires List.In];tauto. Qed.
Let T3642:TE.vtyp 3642%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wire_type;cbn[DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wires List.In];tauto. Qed.
Let T4301:TE.vtyp 4301%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 4301%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 46(erefl true))). Qed.
Let T4299:TE.vtyp 4299%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 4299%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 73(erefl true))). Qed.
Let T4943:TE.vtyp 4943%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 4943%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 0(erefl true))). Qed.
Let T4942:TE.vtyp 4942%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 4942%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 1(erefl true))). Qed.
Let T4941:TE.vtyp 4941%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 4941%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 2(erefl true))). Qed.
Let T4940:TE.vtyp 4940%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 4940%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 3(erefl true))). Qed.
Let T4939:TE.vtyp 4939%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 4939%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 4(erefl true))). Qed.
Let T4937:TE.vtyp 4937%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 4937%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 5(erefl true))). Qed.
Let T4938:TE.vtyp 4938%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 4938%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 12(erefl true))). Qed.
Let T4326:TE.vtyp 4326%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 4326%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 13(erefl true))). Qed.
Let T3713:TE.vtyp 3713%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wire_type;cbn[DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wires List.In];tauto. Qed.
Let T106:TE.vtyp 106%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wire_type;cbn[DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wires List.In];tauto. Qed.
Let T3745:TE.vtyp 3745%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 3745%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 14(erefl true))). Qed.
Let N4943:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4943%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (3643%num)) (@Eref VarOrder.T (3642%num)))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 0(erefl true)).
Let N4942:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4942%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4943%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 1(erefl true)).
Let N4941:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4941%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4301%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 2(erefl true)).
Let N4940:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4940%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4942%num)) (@Eref VarOrder.T (4941%num)))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 3(erefl true)).
Let N4939:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4939%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4299%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 4(erefl true)).
Let N4937:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4937%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4940%num)) (@Eref VarOrder.T (4939%num)))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 5(erefl true)).
Let N4326:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4326%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4938%num)) (@Eref VarOrder.T (4937%num)))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 13(erefl true)).
Let N3741:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3741%num (@Eref VarOrder.T (3745%num))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 15(erefl true)).
Let N3745:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3745%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (106%num)) (@Eref VarOrder.T (3713%num)))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 14(erefl true)).
Let N3726:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3726%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (106%num)) (@Eref VarOrder.T (3713%num)))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 16(erefl true)).
Theorem fault_blocks_ready :
 (Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) \/(Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 Store.acc 3713%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Fault.
 have Zero4937:Store.acc 4937%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { destruct Fault as[Current|[Load|Store]].
   - have One4943:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4943%num 3643%num 3642%num T3643 T3642 Current N4943.
     have Zero4942:=DUTLSExecMisaligned.DUTLSExecMisaligned.eq_false_of_true choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4942%num 4943%num T4943 One4943 N4942.
     have Zero4940:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4940%num 4942%num 4941%num T4942 T4941(or_introl Zero4942)N4940.
     exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4937%num 4940%num 4939%num T4940 T4939(or_introl Zero4940)N4937).
   - have Zero4941:=DUTLSExecMisaligned.DUTLSExecMisaligned.eq_false_of_true choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4941%num 4301%num T4301 Load N4941.
     have Zero4940:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4940%num 4942%num 4941%num T4942 T4941(or_intror Zero4941)N4940.
     exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4937%num 4940%num 4939%num T4940 T4939(or_introl Zero4940)N4937).
   - have Zero4939:=DUTLSExecMisaligned.DUTLSExecMisaligned.eq_false_of_true choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4939%num 4299%num T4299 Store N4939.
     exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4937%num 4940%num 4939%num T4940 T4939(or_intror Zero4939)N4937). }
 have Zero4326:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4326%num 4938%num 4937%num T4938 T4937(or_intror Zero4937)N4326.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3713%num 4326%num 1(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 74(erefl true))T3713.
 by rewrite Alias Zero4326.
Qed.
Theorem fault_blocks_snapshots :
 (Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) \/(Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 Store.acc 3741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3726%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Fault. have Ready:=fault_blocks_ready Fault. split.
 - have Zero3745:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3745%num 106%num 3713%num T106 T3713(or_intror Ready)N3745.
   have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3741%num(@Eref VarOrder.T 3745%num)N3741(erefl true).
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   by rewrite T3745 Zero3745 in Value.

 - exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3726%num 106%num 3713%num T106 T3713(or_intror Ready)N3726).
Qed.
End Actual.
Print Assumptions fault_blocks_snapshots.
End DUTMemoryRequestPipelineFaultBlocksCapture.
