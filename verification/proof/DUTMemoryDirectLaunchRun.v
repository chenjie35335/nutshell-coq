From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryDirectLaunchControls DUTMemoryQueryLaunchStep DUTLSURequestIdleState UIntComparisonZero EXMemoryRequestPipelineTrace.
Module DUTMemoryDirectLaunchRun.
Theorem output_none_cpu_selects_direct q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 output=None ->is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3707%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> History Empty CPU.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[QueryWidth[OutputWidth[QueryCredit OutputCredit]]]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have OutputZero:is_zero(Store.acc 3554%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in OutputCredit. rewrite Empty in OutputCredit.
   case Flag:(is_zero(Store.acc 3554%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in OutputCredit;first exact Flag.
   destruct OutputCredit as[c Impossible]. discriminate Impossible. }
 have Source:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.output_source view.
 case Bypass:(is_zero(Store.acc 3707%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Source.
 - have Fitted:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.fit_one_zero _ OutputZero.
   rewrite Fitted in Source. rewrite Source in CPU. discriminate CPU.
 - have Request:is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { case Flag:(is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
     have Fitted:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.fit_one_zero _ Flag.
     rewrite Fitted in Source. rewrite Source in CPU. discriminate CPU. }
   have T3626:TE.vtyp 3626%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
   { apply DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.node_type;cbn[DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.targets List.In];tauto. }
   have NCmp:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3707%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 3626%num)(@Econst VarOrder.T(Fuint 1)[::false]))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 3(erefl true)).
   have[_ Cmp]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3707%num _ NCmp(erefl true).
   rewrite value_binary in Cmp. cbn[LoFirrtl.type_of_fexpr]in Cmp. rewrite T3626 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Cmp.
   change(Store.acc 3707%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false]])in Cmp.
   have Equal:UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false]=true.
   { case Bit:(UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false])in Cmp;first exact Bit.
     rewrite Cmp in Bypass. discriminate Bypass. }
   have Zero:is_zero(Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by exact(UIntComparisonZero.UIntComparisonZero.equality_preserves_zero _ _ Equal).
   have NMode:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3626%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3733%num)(@Eref VarOrder.T 3732%num))(DUTMemoryQueryLaunchBindings.DUTMemoryQueryLaunchBindings.statement_by_index 2(erefl true)).
   have[Ty Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3626%num _ NMode(erefl true).
   rewrite -Ty T3626 in Value.
   have Width:size(Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have Word:=@is_zero_zeros _ Zero. rewrite Width in Word.
   split;first exact Request. split;first exact Word.
   by rewrite Cmp Equal.
Qed.
Theorem cpu_handshake_next_inner q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 output=None ->is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 92%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 2 else from_nat 2 0.
Proof.
 move=> History Empty CPU Ready.
 have[Request[Mode Bypass]]:=output_none_cpu_selects_direct q choices initial whole k states tokens stores entry labels cache query output phase previous inputs view History Empty CPU.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root Width]]:=DUTMemoryQueryLaunchStep.DUTMemoryQueryLaunchStep.history_inner_width _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have Idle:=DUTLSURequestIdleState.DUTLSURequestIdleState.request_requires_idle_state view Request.
 have Word:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0.
 { have Zero:=@is_zero_zeros _ Idle. rewrite Width in Zero. exact Zero. }
 have[First Other]:=DUTMemoryDirectLaunchControls.DUTMemoryDirectLaunchControls.direct_launch_controls view Request Mode Ready.
 have Cases:=DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_0 view Word. rewrite First Other in Cases.
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 rewrite Cases in Next. exact Next.
Qed.
Print Assumptions output_none_cpu_selects_direct.
Print Assumptions cpu_handshake_next_inner.
End DUTMemoryDirectLaunchRun.
