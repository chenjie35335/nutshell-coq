From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require EXFunctionHistoryRaw EXWBCheckerOrderedHistory WBUALUContract WBUControlFields ALUWritebackPipelineContracts.
From NutProof Require DUTRFSharedRegisterView.
Module CheckerPastWritebackViews.
Lemma history_run choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 exists previous inputs,LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::NutCoreModel.lo_module_0](0%num)[::]previous inputs false=Some states.
Proof.
 intros History. destruct History as [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 tokens stores v0 v1 Past Evaluate].
 - exists initial,inputs. exact Evaluate.
 - exists s0,i1. exact Evaluate.
Qed.
Theorem checker_writeback_views choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall phase previous inputs (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists cycle older i0 s0 i1 s1 slots origin
 (ex_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (wb_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1) after_inputs
 (after_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)s1 after_inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::NutCoreModel.lo_module_0]0%num[::]s1 after_inputs false=Some states /\
 ActualFlatEdgeView.ActualFlatEdgeView.view_state current=ActualFlatEdgeView.ActualFlatEdgeView.view_state after_view /\
 k=cycle.+2 /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle s0 slots origin /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token slots=Some owner /\
 stores owner=origin owner /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 s1
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)
 (EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)origin) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)=Some owner /\
 (forall p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store current)=
 Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state wb_view))) /\
 (Store.acc(7967%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 0 ->
 Store.acc(8025%num)(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(41695%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view))).
Proof.
 intros History phase current_previous current_inputs current owner Slot.
 destruct History as [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 tokens stores v0 v1 History Evaluate];first discriminate Slot.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Slot.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]in Slot.
 destruct(is_zero(Store.acc(7922%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0)));last discriminate Slot.
 have [last [_ [_ [BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have PreserveWB:=EXFunctionHistory.EXFunctionHistory.record_issue_old k (ActualRegisterLane.ActualRegisterLane.lane_store v0)stores _ owner BoundWB Slot.
 have WBHistory:=History. have WBSlot:=Slot.
 destruct History as [initial_inputs initial k inputs states view Initialize Evaluate0 |
 j previous a0 t0 a1 t1 slots origin u0 u1 Past Evaluate0];first discriminate Slot.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Slot.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in Slot.
 destruct(is_zero(Store.acc(1297%num)(ActualRegisterLane.ActualRegisterLane.lane_store u0)) &&
 is_zero(Store.acc(8320%num)(ActualRegisterLane.ActualRegisterLane.lane_store u0)) &&
 ~~is_zero(Store.acc(8256%num)(ActualRegisterLane.ActualRegisterLane.lane_store u0)))eqn:Enabled;last discriminate Slot.
 have [last0 [_ [BoundEX _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Past).
 have PreserveEX:=EXFunctionHistory.EXFunctionHistory.record_issue_old j (ActualRegisterLane.ActualRegisterLane.lane_store u0)origin _ owner BoundEX Slot.
 have Capture:is_zero(Store.acc(8256%num)(ActualRegisterLane.ActualRegisterLane.lane_store u0))=false.
 { move/andP:Enabled=>[_ NotZero]. exact(negbTE NotZero). }
 exists j,previous,a0,t0,a1,t1,slots,origin,u0,u1,i1,v1.
 split;first exact Evaluate.
 have SameCurrent:ActualFlatEdgeView.ActualFlatEdgeView.view_state current=ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
 { have Root:=ActualFlatEdgeView.ActualFlatEdgeView.view_root current. rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root v1)in Root. symmetry;exact(Some_inj Root). }
 split;first exact SameCurrent. split;first reflexivity. split;first exact Past. split;first exact Slot.
 split;first by rewrite PreserveWB PreserveEX.
 split;first exact WBHistory. split;first exact WBSlot.
 split.
 - move=>p Member.
   have CurrentState:ActualFlatEdgeView.ActualFlatEdgeView.view_state current=ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Root:=ActualFlatEdgeView.ActualFlatEdgeView.view_root current.
     rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root v1)in Root. inversion Root. reflexivity. }
   have WBState:ActualFlatEdgeView.ActualFlatEdgeView.view_state v0=ActualFlatEdgeView.ActualFlatEdgeView.view_state u1.
   { have Root:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0.
     rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root u1)in Root. inversion Root. reflexivity. }
   have Carry:=DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_two_views p _ _ _ _ _ _ _ _ v0 v1 Member.
   unfold ActualRegisterLane.ActualRegisterLane.lane_store in Carry|-*.
   by rewrite CurrentState -WBState.
 - intro FU.
 have [RunPrevious [RunInputs Run0]]:=history_run _ _ _ _ _ Past.
 have [before [after [BeforeRoot [AfterRoot Carry]]]]:=ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_two_real_cycles choices(LoFormalExpr.LoFormalExpr.Cycle j)(LoFormalExpr.LoFormalExpr.Cycle j.+1)RunPrevious RunInputs t0 a1 t1 Run0 Evaluate0.
 rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root u0)in BeforeRoot. inversion BeforeRoot;subst before.
 rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root u1)in AfterRoot. inversion AfterRoot;subst after.
 have [FuCaptured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle j)(LoFormalExpr.LoFormalExpr.Cycle j.+1)previous a0 t0 a1 t1 u0 u1 Capture.
 have Selected:Store.acc(7879%num)(ActualRegisterLane.ActualRegisterLane.lane_store u1)=from_nat 3 0.
 { rewrite FuCaptured FU. reflexivity. }
 have [wb [Root Data]]:=WBUALUContract.wbu_alu_successful_evaluation choices(LoFormalExpr.LoFormalExpr.Cycle j.+1)t0 a1 false t1 Evaluate0.
 rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root u1)in Root. inversion Root;subst wb.
 rewrite (Data Selected)(Carry Capture)ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. reflexivity.
Qed.
Print Assumptions checker_writeback_views.
End CheckerPastWritebackViews.
