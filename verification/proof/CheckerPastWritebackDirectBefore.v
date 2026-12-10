From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CheckerPastALUWriteback EXFunctionHistoryRaw EXWBCheckerOrderedHistory WBUALUContract WBUControlFields ALUWritebackPipelineContracts.
Module CheckerPastWritebackDirectBefore.
Theorem checker_writeback_direct_before choices k older i0 s0 i1 s1 tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores)
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)=Some owner ->
 exists cycle previous a0 t0 a1 slots origin
 (u0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous a0 t0)
 (u1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)t0 a1 s0),
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]t0 a1 false=Some s0 /\
 ActualFlatEdgeView.ActualFlatEdgeView.view_state v0=ActualFlatEdgeView.ActualFlatEdgeView.view_state u1 /\ k=cycle.+1 /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle t0 slots origin /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token slots=Some owner /\stores owner=origin owner /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 s0(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store u0)slots)(EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store u0)origin) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store u0)slots)=Some owner /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner /\
 (Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store u0)=from_nat 3 0 ->
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store u0))).
Proof.
 move=>EvaluateAfter Slot.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]in Slot.
 case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in Slot;last discriminate Slot.
 have WBHistory:=History. have WBSlot:=Slot.
 destruct History as[initial_inputs initial k inputs states view Initialize Evaluate0|j previous a0 t0 a1 t1 slots origin u0 u1 Past Evaluate0];first discriminate Slot.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in Slot.
 case Enabled:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store u0))&&is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store u0))&&~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store u0)))in Slot;last discriminate Slot.
 have[last0[_[BoundEX _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Past).
 have PreserveEX:=EXFunctionHistory.EXFunctionHistory.record_issue_old j(ActualRegisterLane.ActualRegisterLane.lane_store u0)origin _ owner BoundEX Slot.
 have Capture:is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store u0))=false.
 { move/andP:Enabled=>[_ NotZero]. exact(negbTE NotZero). }
 have Same:ActualFlatEdgeView.ActualFlatEdgeView.view_state v0=ActualFlatEdgeView.ActualFlatEdgeView.view_state u1.
 { have One:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. have Two:=ActualFlatEdgeView.ActualFlatEdgeView.view_root u1. rewrite One in Two. exact(Some_inj Two). }
 exists j,previous,a0,t0,a1,slots,origin,u0,u1.
 split;first exact Evaluate0. split;first exact Same. split;first reflexivity. split;first exact Past. split;first exact Slot. split;first exact PreserveEX. split;first exact WBHistory. split;first exact WBSlot. split;first exact WBSlot.
 move=>FU.
 change(Store.acc 8025%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0))=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store u0))).
 rewrite Same.

 have [RunPrevious [RunInputs Run0]] :=CheckerPastALUWriteback.CheckerPastALUWriteback.history_run _ _ _ _ _ Past.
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
Print Assumptions checker_writeback_direct_before.
End CheckerPastWritebackDirectBefore.
