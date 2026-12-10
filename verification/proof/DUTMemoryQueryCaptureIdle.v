From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowExecution DUTMemoryRequestPipelineSuccessfulNoFault DUTMemoryRequestPipelineControl DUTLSUPFRoute.
From NutProof Require Import LoExpressionFacts.
From NutProof Require EXMemoryWalkerPhaseValidity DUTMemoryRequestPipelineQueryReadyTypes DUTMemoryRequestPipelineReturnActual DUTMemoryProductiveWalkerMath BooleanNodeZero.
Module DUTMemoryQueryCaptureIdle.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma idle_guard_state {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 ->
 Store.acc 4951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=> Width Guard. have[a[b[c Mode]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.three_bits _ Width.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4951%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4298%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 6(erefl true)).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4951%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4298%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false])) Node(erefl true).
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view)Mode in Value.
 destruct a,b,c;cbn in Value;rewrite Value in Guard;try discriminate Guard;exact Mode.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=first[
 apply DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wire_type;cbn[DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wires List.In];tauto|
 apply DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1;cbn[DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 List.In];tauto|
 apply DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wire_type;cbn[DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wires List.In];tauto|
 apply DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.node_type;cbn[DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.targets List.In];tauto].
Ltac control_member:=apply DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.member_pending;cbn[DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.statements List.In];tauto.
Let T4951:TE.vtyp 4951%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3616:TE.vtyp 3616%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T4949:TE.vtyp 4949%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T4948:TE.vtyp 4948%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T4946:TE.vtyp 4946%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T4945:TE.vtyp 4945%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T4944:TE.vtyp 4944%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3610:TE.vtyp 3610%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T4938:TE.vtyp 4938%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T4937:TE.vtyp 4937%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T4326:TE.vtyp 4326%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3713:TE.vtyp 3713%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T106:TE.vtyp 106%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3730:TE.vtyp 3730%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3626:TE.vtyp 3626%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Theorem capture_requires_walk_idle:
 size(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 ->
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>Width Capture.
 have N4951:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4951%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 4298%num)(@Econst VarOrder.T(Fuint 3)[::false;false;false]))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 6(erefl true)).
 have Word:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 4951%positive(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 4298%num)(@Econst VarOrder.T(Fuint 3)[::false;false;false]))T4951(erefl true)N4951.
 case Bit:(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 4951%positive)in Word;first exact(idle_guard_state view Width Word).
 have N4949:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4949%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3616%num)(@Eref VarOrder.T 4951%num))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 7(erefl true)).
 have Zero4949:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::] _ _ 4949%num 3616%num 4951%num T3616 T4951(or_intror Word)N4949.
 have N4946:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4946%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 4949%num)(@Eref VarOrder.T 4948%num))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 9(erefl true)).
 have Zero4946:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::] _ _ 4946%num 4949%num 4948%num T4949 T4948(or_introl Zero4949)N4946.
 have N4944:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4944%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 4946%num)(@Eref VarOrder.T 4945%num))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 11(erefl true)).
 have Zero4944:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::] _ _ 4944%num 4946%num 4945%num T4946 T4945(or_introl Zero4946)N4944.
 have N4938:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4938%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 4944%num)(@Eref VarOrder.T 3610%num))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 12(erefl true)).
 have Zero4938:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::] _ _ 4938%num 4944%num 3610%num T4944 T3610(or_introl Zero4944)N4938.
 have N4326:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4326%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 4938%num)(@Eref VarOrder.T 4937%num))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 13(erefl true)).
 have Zero4326:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::] _ _ 4326%num 4938%num 4937%num T4938 T4937(or_introl Zero4938)N4326.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3713%num 4326%num 1(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 74(erefl true))T3713.
 have Ready:Store.acc 3713%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite Alias Zero4326.
 have N3730:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3730%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 106%num)(@Eref VarOrder.T 3713%num))ltac:(control_member).
 have N3729:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3729%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3730%num)(@Eref VarOrder.T 3626%num))ltac:(control_member).
 have Zero3730:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::] _ _ 3730%num 106%num 3713%num T106 T3713(or_intror Ready)N3730.
 have Disabled:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::] _ _ 3729%num 3730%num 3626%num T3730 T3626(or_introl Zero3730)N3729.
 rewrite Disabled in Capture. discriminate Capture.
Qed.
Theorem empty_idle_next_zero:
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 0.
Proof.
 move=>Need Out Mode Empty.
 have[Raw Rest]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view false false false Need Out Mode.
 have Input:DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 3622%positive=false.
 { unfold DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values.
   rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 view)(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.fit_one_zero _ Empty). reflexivity. }
 have[B0[B1[B2 Other]]]:=DUTMemoryProductiveWalkerMath.DUTMemoryProductiveWalkerMath.empty_idle(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Input.
 rewrite B0 B1 B2 in Raw.
 have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next.
 rewrite Next Raw. by case:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
End Actual.
Theorem execution_capture_idle q choices initial whole k previous edge_inputs states view tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>E Capture.
 have[a[b[c[Mode Good]]]]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_valid_phase q choices initial whole k previous edge_inputs states view tokens stores entry labels cache query output E.
 have Width:size(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite Mode.
 exact(capture_requires_walk_idle view Width Capture).
Qed.
Theorem new_query_starts_idle q choices initial whole k previous edge_inputs states view tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k previous edge_inputs states view tokens stores entry labels cache query output ->
 query=None ->
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 0.
Proof.
 move=>E QueryNone Capture.
 have Mode:=execution_capture_idle q choices initial whole k previous edge_inputs states view tokens stores entry labels cache query output E Capture.
 have[Need Out]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_control_widths q choices initial whole k previous edge_inputs states view tokens stores entry labels cache query output E.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[QWidth[OWidth[QCredit OCredit]]]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as SameState. subst state.
 have Empty:is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { change(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))query)in QCredit.
   unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in QCredit.
   case Bit:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in QCredit;first exact Bit.
   destruct QCredit as[c At]. rewrite QueryNone in At. discriminate At. }
 exact(empty_idle_next_zero view Need Out Mode Empty).
Qed.
Print Assumptions capture_requires_walk_idle.
Print Assumptions execution_capture_idle.
Print Assumptions new_query_starts_idle.
End DUTMemoryQueryCaptureIdle.
