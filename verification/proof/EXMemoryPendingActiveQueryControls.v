From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowInvariant EXMemoryQueryCaptureCacheExclusion EXMemoryPendingBackendQuiet DUTMemoryDirectLaunchRun DUTLSUWaitingReportHold DUTMemoryOutValidNoFault DUTLSUPFRoute DUTMemoryQuietBusyState DUTMemoryQueryAlreadyOutFinish DUTMemoryQueryAlreadyOutObserve DUTMemoryPendingResetEquality.
Module EXMemoryPendingActiveQueryControls.
Theorem active_query_controls q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)c:
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->query=Some c ->
 output=None /\ ~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache /\
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 ~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache) /\
 Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> History Flow At.
 have Empty:output=None.
 { have Separate:=EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.credits_separate _ _ _ _ _ _ Flow.
   destruct Separate as[None|None];last exact None. rewrite At in None. discriminate None. }
 have NoOldCPU:~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache.
 { move=> Credit. have[_[None _]]:=EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cache_stage _ _ _ _ _ _ Flow Credit.
   rewrite At in None. discriminate None. }
 have Busy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { have Cases:=EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_stage _ _ _ _ _ _ Flow c At.
   destruct Cases as[Word|Word];rewrite Word;reflexivity. }
 have NoCPU:is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case CPU:(is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have[Request _]:=DUTMemoryDirectLaunchRun.DUTMemoryDirectLaunchRun.output_none_cpu_selects_direct q choices initial whole k states tokens stores entry labels cache query output phase previous inputs view History Empty CPU.
   have None:=DUTLSUWaitingReportHold.DUTLSUWaitingReportHold.waiting_no_request view Busy.
   rewrite None in Request. discriminate Request. }
 have NoNewCPU:=EXMemoryQueryCaptureCacheExclusion.EXMemoryQueryCaptureCacheExclusion.no_new_cpu_credit q choices initial whole k states tokens stores entry labels cache query output phase previous inputs view History NoOldCPU NoCPU.
 have Backend:=EXMemoryPendingBackendQuiet.EXMemoryPendingBackendQuiet.no_cpu_credit_backend_false q choices initial whole k states tokens stores entry labels cache query output phase previous inputs view History NoOldCPU.
 exact(conj Empty(conj NoOldCPU(conj Busy(conj NoCPU(conj NoNewCPU Backend))))).
Qed.
Theorem fault_has_no_output choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (previous:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store previous)=from_nat 3 1 ->
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> FU Fault.
 case Valid:(is_zero(Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have[Load Store]:=DUTMemoryOutValidNoFault.DUTMemoryOutValidNoFault.valid_no_fault choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before previous view FU Valid.
 have Clear:=DUTLSUPFRoute.DUTLSUPFRoute.clear_route view Load Store.
 rewrite Fault in Clear. discriminate Clear.
Qed.
Theorem active_next_phases choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (previous:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store previous)=from_nat 3 1 ->
 (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 \/ Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2) ->
 (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) ->
 Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 let next:=LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)in
 (Store.acc 45243%num next=from_nat 2 0 \/ Store.acc 45243%num next=from_nat 2 1 \/ Store.acc 45243%num next=from_nat 2 2) /\
 (Store.acc 45243%num next=from_nat 2 0 ->Store.acc 3542%num next=[::false]) /\
 (Store.acc 45243%num next=from_nat 2 1 ->Store.acc 3542%num next=[::false]) /\
 (is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 45243%num next=(if is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 2 else from_nat 2 0) /\Store.acc 3542%num next=[::false]).
Proof.
 move=> FU Modes FirstFlag Backend next.
 have ResetEqual:Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { rewrite -(DUTMemoryPendingResetEquality.DUTMemoryPendingResetEquality.cache_query_reset view).
   exact(DUTMemoryPendingResetEquality.DUTMemoryPendingResetEquality.cache_inner_reset view). }
 have ResetFlag:is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 3542%num next=[::false].
 { move=> Reset. unfold next. rewrite(DUTMemoryQueryAlreadyOutStep.DUTMemoryQueryAlreadyOutStep.actual_next_flag view)ResetEqual Reset. reflexivity. }
 have OutAlias:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3700 view.
 have OutWidth:size(Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite OutAlias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ob OutWord]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ OutWidth.
 have PFWhenOut:Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 45249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { move=> Out. have Valid:is_zero(Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Out.
   have[Load Store]:=DUTMemoryOutValidNoFault.DUTMemoryOutValidNoFault.valid_no_fault choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before previous view FU Valid.
   have Clear:=DUTLSUPFRoute.DUTLSUPFRoute.clear_route view Load Store.
   by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_45249 view)(DUTLSUPFRoute.DUTLSUPFRoute.alias_44943 view)Clear. }
 have TransferFlag:is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 3542%num next=[::false].
 { exact(DUTMemoryQueryAlreadyOutObserve.DUTMemoryQueryAlreadyOutObserve.capture_next_false view). }
 destruct Modes as[One|Two].
 - have OldFlag:=FirstFlag One.
   have Cases:=DUTMemoryQuietBusyState.DUTMemoryQuietBusyState.mode1_next_cases view One.
   have OutNext:Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 45243%num next=(if is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 2 else from_nat 2 0).
   { move=> Out. have Next:=DUTMemoryQueryAlreadyOutFinish.DUTMemoryQueryAlreadyOutFinish.first_output_next_inner view One OldFlag Out.
     rewrite(PFWhenOut Out)in Next. exact Next. }
   have SmallFlag:forall n,List.In n[::0;1] ->Store.acc 45243%num next=from_nat 2 n ->Store.acc 3542%num next=[::false].
   { move=> n Small Word. destruct ob.
     - have Next:=OutNext OutWord.
       case Reset:(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
       + destruct Small as[Same|[Same|[]]];subst n;rewrite Next in Word;discriminate Word.
       + exact(ResetFlag Reset).
     - exact(DUTMemoryQueryAlreadyOutStep.DUTMemoryQueryAlreadyOutStep.false_quiet_next_false view OldFlag OutWord). }
   split;first exact Cases. split;first exact(SmallFlag 0(or_introl erefl)). split;first exact(SmallFlag 1(or_intror(or_introl erefl))).
   move=> Capture. have[Out Ready]:=DUTMemoryQueryAlreadyOutObserve.DUTMemoryQueryAlreadyOutObserve.capture_fire_words view Capture.
   exact(conj(OutNext Out)(TransferFlag Capture)).
 - have Next:=DUTMemoryQuietBusyState.DUTMemoryQuietBusyState.mode2_no_backend_next view Two Backend.
   split.
   + case Reset:(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
     * right;right;exact Next.
     * left;exact Next.
   + split.
     * move=> Word. case Reset:(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
       -- rewrite Next in Word. discriminate Word.
       -- exact(ResetFlag Reset).
     * split.
       -- move=> Word. case Reset:(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;rewrite Next in Word;discriminate Word.
       -- move=> Capture. exact(conj Next(TransferFlag Capture)).
Qed.
Print Assumptions active_next_phases.
Theorem mode1_clear_next {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 1 \/
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 2.
Proof.
 move=> Word PF Reset.
 have InnerPF:Store.acc 45249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_45249 view)(DUTLSUPFRoute.DUTLSUPFRoute.alias_44943 view)PF. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45510%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45475%num)(@Eref VarOrder.T 45249%num))(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 12(erefl true)).
 have T44939:TE.vtyp 44939%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.wire_type;cbn[DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.wires List.In];tauto. }
 have T44943:TE.vtyp 44943%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.wire_type;cbn[DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.wires List.In];tauto. }
 have T45475:TE.vtyp 45475%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { have Ty:=proj1(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45475%num(@Eref VarOrder.T 44939%num)(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 10(erefl true))). cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T44939 in Ty. exact Ty. }
 have T45249:TE.vtyp 45249%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { have Ty:=proj1(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45249%num(@Eref VarOrder.T 44943%num)(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 11(erefl true))). cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T44943 in Ty. exact Ty. }
 have Zero:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45510%num 45475%num 45249%num T45475 T45249(or_intror InnerPF)Node.
 have Width:size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite Word size_from_nat.
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 rewrite(DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_1 view Word)Reset Zero in Next.
 case First:(is_zero(Store.acc 45508%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
 - left;exact Next.
 - right;exact Next.
Qed.
Print Assumptions mode1_clear_next.
Print Assumptions active_query_controls.
Print Assumptions fault_has_no_output.
End EXMemoryPendingActiveQueryControls.
