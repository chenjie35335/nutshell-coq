From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryOutputQueryClearBindings DUTLSUPFRoute DUTLSExecMisaligned EXMemoryPendingBusyPipelineStep EXMemoryRequestPipelineTrace.
Module DUTMemoryPendingQueryFaultClear.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.wire_type;cbn[DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.wires List.In];tauto.
Let T3643:TE.vtyp 3643%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3642:TE.vtyp 3642%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3616:TE.vtyp 3616%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3700:TE.vtyp 3700%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3731:TE.vtyp 3731%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let N4933:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4933%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 3643%num)(@Eref VarOrder.T 3642%num))(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 4(erefl true)).
Let N4934:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4934%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3616%num)(@Eref VarOrder.T 3700%num))(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 3(erefl true)).
Let N4316:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4316%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 4934%num)(@Eref VarOrder.T 4933%num))(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 5(erefl true)).
Theorem fault_clear_gate:Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 3731%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Fault.
 have WL:size(Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have WS:size(Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[lb Load]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ WL.
 have[sb Store]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ WS.
 have Present:Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct lb;first by left.
   destruct sb;first by right.
   have Quiet:=DUTLSUPFRoute.DUTLSUPFRoute.clear_route view Load Store.
   rewrite Quiet in Fault. discriminate Fault. }
 have T4933:=proj1 N4933. cbn[LoFirrtl.type_of_fexpr]in T4933. rewrite T3643 T3642 in T4933.
 change(TE.vtyp 4933%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T4933.
 have T4934:=proj1 N4934. cbn[LoFirrtl.type_of_fexpr]in T4934. rewrite T3616 T3700 in T4934.
 change(TE.vtyp 4934%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T4934.
 have One4933:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4933%num 3643%num 3642%num T3643 T3642 Present N4933.
 have Clear:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4316%num 4934%num 4933%num T4934 T4933(or_intror One4933)N4316.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3731%num 4316%num 1(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 6(erefl true))T3731.
 by rewrite Alias Clear.
Qed.
End Actual.
Theorem fault_drains_query q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query=None.
Proof.
 move=> History Busy Fault.
 have Clear:=fault_clear_gate view Fault.
 have[Request[Capture Rest]]:=EXMemoryPendingBusyPipelineStep.EXMemoryPendingBusyPipelineStep.busy_preserves_pending_query view k tokens entry query Busy.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[Width Fields]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have Next:=DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_state view Width.
 unfold DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3565,
 DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3727,
 DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3728 in Next.
 rewrite Capture Clear in Next.
 have Empty:Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
 { case Reset:(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;
   case Flush:(is_zero(Store.acc 76%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;exact Next. }
 split;first exact Empty.
 unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query. rewrite Empty. reflexivity.
Qed.
Print Assumptions fault_clear_gate.
Print Assumptions fault_drains_query.
End DUTMemoryPendingQueryFaultClear.
