From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineReturnValueBase DUTMemoryRequestPipelineHitNoFault.
Module DUTMemoryRequestPipelineHitFaultBlocksOutput.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let T3643:= DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3643 view.
Let T3642:= DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3642 view.
Let T5246:= DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5246 view.
Let T5245:= DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5245 view.
Let T5244:= DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5244 view.
Let T5243:= DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5243 view.
Let T5242:= DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5242 view.
Let T4947:= DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4947 view.
Let T4936:= DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view.
Let T4959:TE.vtyp 4959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. Qed.
Let N5245:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5245%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (3643%num)) (@Eref VarOrder.T (3642%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 157(erefl true)).
Let N5244:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5244%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5246%num)) (@Eref VarOrder.T (5245%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 158(erefl true)).
Let N5242:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5242%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5244%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 159(erefl true)).
Let N4947:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4947%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5243%num)) (@Eref VarOrder.T (5242%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 160(erefl true)).
Let N4959:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4959%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4947%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 62(erefl true)).
Let N4955:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4955%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (4959%num)))(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 63(erefl true)).
Theorem hit_fault_disables_output:
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 (Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Hit Fault.
 have One5245:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5245%num 3643%num 3642%num T3643 T3642 Fault N5245.
 have One5244:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5244%num 5246%num 5245%num T5246 T5245(or_intror One5245)N5244.
 have Zero5242:=DUTLSExecMisaligned.DUTLSExecMisaligned.eq_false_of_true choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5242%num 5244%num T5244 One5244 N5242.
 have Zero4947:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4947%num 5243%num 5242%num T5243 T5242(or_intror Zero5242)N4947.
 have[_ Value4959]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4959%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4947%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) N4959(erefl true).
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value4959.
 cbn[LoFirrtl.type_of_fexpr]in Value4959. rewrite T4947 Zero4947 in Value4959.
 have One4959:Store.acc 4959%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Value4959.
 have[_ Value4955]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4955%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (4959%num))) N4955(erefl true).
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value4955.
 cbn[LoFirrtl.type_of_fexpr]in Value4955. rewrite T4936 T4959 Hit One4959 in Value4955.
 have One4955:Store.acc 4955%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Value4955.
 exact(DUTMemoryRequestPipelineHitNoFault.DUTMemoryRequestPipelineHitNoFault.hit_fault_disables_output view One4955 Fault).
Qed.
End Actual.
Print Assumptions hit_fault_disables_output.
End DUTMemoryRequestPipelineHitFaultBlocksOutput.
