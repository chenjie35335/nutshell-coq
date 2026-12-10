From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemorySelectedCPUReadyBindings DUTMemoryArbiterCacheStep DUTMemoryArbiterHandshake.
Module DUTMemorySelectedCPUReady.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.wire_type;cbn[DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.wires List.In];tauto.
Let T7276:TE.vtyp 7276%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. typ. Qed.
Let T7258:TE.vtyp 7258%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. typ. Qed.
Let T7198:TE.vtyp 7198%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T7268:TE.vtyp 7268%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T7241:TE.vtyp 7241%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T91:TE.vtyp 91%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T92:TE.vtyp 92%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let N7313:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7313%num ((@Emux VarOrder.T (@Eref VarOrder.T (7210%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Econst VarOrder.T (Fuint 2) [:: true; true])))(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 0(erefl true)).
Let N7312:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7312%num ((@Emux VarOrder.T (@Eref VarOrder.T (7216%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (7313%num))))(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 1(erefl true)).
Let N7311:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7311%num ((@Emux VarOrder.T (@Eref VarOrder.T (7222%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (7312%num))))(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 2(erefl true)).
Let N7310:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7310%num ((@Eref VarOrder.T (7311%num)))(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 3(erefl true)).
Let N7279:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7279%num ((@Emux VarOrder.T (@Eref VarOrder.T (7299%num)) (@Eref VarOrder.T (7276%num)) (@Eref VarOrder.T (7310%num))))(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 4(erefl true)).
Let N7307:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7307%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7276%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 6(erefl true)).
Let N7306:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7306%num ((@Emux VarOrder.T (@Eref VarOrder.T (7299%num)) (@Eref VarOrder.T (7307%num)) (@Econst VarOrder.T (Fuint 1) [:: true])))(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 7(erefl true)).
Let N7289:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7289%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (7306%num)) (@Eref VarOrder.T (7198%num))))(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 8(erefl true)).
Let N7257:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7257%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (7198%num)) (@Eref VarOrder.T (7268%num))))(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 12(erefl true)).
Let T7313:TE.vtyp 7313%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. have Ty:=proj1 N7313. cbn[LoFirrtl.type_of_fexpr]in Ty. exact Ty. Qed.
Let T7312:TE.vtyp 7312%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. have Ty:=proj1 N7312. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T7313 in Ty. exact Ty. Qed.
Let T7311:TE.vtyp 7311%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. have Ty:=proj1 N7311. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T7312 in Ty. exact Ty. Qed.
Let T7310:TE.vtyp 7310%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. have Ty:=proj1 N7310. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T7311 in Ty. exact Ty. Qed.
Let T7307:TE.vtyp 7307%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N7307. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite ?T7276 in Ty. exact Ty. Qed.
Let T7306:TE.vtyp 7306%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N7306. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T7307 in Ty. exact Ty. Qed.
Theorem chosen_zero_grants_cpu:
 size(Store.acc 7276%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 ->
 LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false;false] ->Store.acc 7306%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Width Chosen.
 have[_ Grant]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)7306%num _ N7306(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Grant. cbn[LoFirrtl.type_of_fexpr]in Grant.
 rewrite T7307 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Grant.
 case Selected:(is_zero(Store.acc 7299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Grant;first exact Grant.
 have[_ Selection]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)7279%num _ N7279(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Selection. cbn[LoFirrtl.type_of_fexpr]in Selection.
 rewrite T7276 T7310 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Selected ?Nat.max_id ?maxnn ?subnn ?zext0 in Selection.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7258%num 7279%num 2(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 5(erefl true))T7258.
 rewrite Alias Selection !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Chosen.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)in Chosen.
 have[_ Equal]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)7307%num _ N7307(erefl true).
 rewrite value_binary in Equal. cbn[LoFirrtl.type_of_fexpr]in Equal.
 rewrite T7276 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Chosen in Equal.
 change(Store.acc 7307%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Equal.
 rewrite Equal in Grant. exact Grant.
Qed.
Theorem selected_cpu_request_ready:
 size(Store.acc 7276%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 ->
 LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false;false] ->
 is_zero(Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 92%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Width Chosen Active.
 have Grant:=chosen_zero_grants_cpu Width Chosen.
 have Fired:Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite(DUTMemoryArbiterCacheStep.DUTMemoryArbiterCacheStep.cache_fire_boolean view)Active.
 have Handshake:=proj1(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.actual_handshake view). rewrite Handshake in Fired.
 have[_ Fire]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 7257%num 7198%num 7268%num T7198 T7268 N7257.
 rewrite Fire in Fired.
 have Both:lsb(Store.acc 7198%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) &&lsb(Store.acc 7268%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by injection Fired.
 have /andP[ReadyBit ValidBit]:=Both.
 have[_ Ready]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 7289%num 7306%num 7198%num T7306 T7198 N7289.
 rewrite Grant ReadyBit in Ready.
 have A7241:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7241%num 7289%num 1(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 9(erefl true))T7241.
 have A91:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 91%num 7241%num 1(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 10(erefl true))T91.
 have A92:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 92%num 91%num 1(DUTMemorySelectedCPUReadyBindings.DUTMemorySelectedCPUReadyBindings.statement_by_index 11(erefl true))T92.
 by rewrite A92 A91 A7241 Ready.
Qed.
End Actual.
Print Assumptions chosen_zero_grants_cpu.
Print Assumptions selected_cpu_request_ready.
End DUTMemorySelectedCPUReady.
