From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTSelectedEXForwardFU DUTForwardingSelectedWriter EXForwardFlushEquality DUTALUForwardValue DUTLSUForwardWriteback WBUFiveLaneContract ALUWritebackPipelineContracts.
Module DUTSelectedEXForwardValue.
Lemma fitted_true_nonzero word : LoCircuit.LoCircuit.fit(Fuint 1)word=[::true] ->is_zero word=false.
Proof.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head.
 destruct word as[|b rest];first discriminate.
 destruct b;[intro Eq;reflexivity|discriminate].
Qed.
Lemma selected_live {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right :
 Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc(8009%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 intro Selected.
 have [Live Rest]:=DUTForwardingSelectedWriter.DUTForwardingSelectedWriter.ex_selected_ports view right Selected.
 have [Alias More]:=ScoreboardProducerView.ScoreboardProducerView.ex_producer_aliases choices phase previous inputs states view.
 rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Live.
 exact(fitted_true_nonzero _ Live).
Qed.
Lemma alu_forward_next_data choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc(8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 is_zero(Store.acc(8009%num)(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc(7967%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 ->
 is_zero(Store.acc(7951%num)(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc(8025%num)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(8017%num)(ActualRegisterLane.ActualRegisterLane.lane_store before).
Proof.
 intros Issue Live FU Flush.
 have Capture:=DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb choices p0 older i0 s0 before Issue Live.
 have Data:=WBUFiveLaneContract.WBUFiveLaneContract.captured_fu_to_next_wb_data choices p0 p1 older i0 s0 i1 s1 before after 0 Logic.eq_refl Capture FU.
 change(Store.acc(8025%num)(ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(8260%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)))in Data.
 have Typ:TE.vtyp(8260%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types before)=Fuint 64.
 { apply WBUFiveLaneCapture.WBUFiveLaneCapture.field_type. exact(WBUFiveLaneBindings.WBUFiveLaneBindings.commit_field WBUFiveLaneBindings.WBUFiveLaneBindings.AluLane). }
 have Member:List.In(@Sfcnct VarOrder.T(8260%num)(@Eref VarOrder.T(41695%num)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts).
 { apply ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_equation_pending. left;reflexivity. }
 have Commit:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection before(8260%num)(41695%num)64 Member Typ.
 have Forward:=DUTALUForwardValue.AFV.alu_forward_value_in_view choices p0 older i0 s0 before Live FU Flush.
 rewrite Data Commit ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. symmetry;exact Forward.
Qed.
Theorem selected_surviving_forward choices owner states tokens stores older inputs next_inputs next_states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs states)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner.+1)states next_inputs next_states)
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices owner states tokens stores) right:
 EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens) ->
 Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 exists writer,
 Nat.lt writer owner /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some writer /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some writer /\
 Store.acc(8025%num)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(8017%num)(ActualRegisterLane.ActualRegisterLane.lane_store before).
Proof.
 intros Present Selected.
 have Live:=selected_live before right Selected.
 have FU:=DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.selected_ex_fu before right Selected.
 have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices owner states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices owner states tokens stores History).
 have [Reset[Flush[Issue NewEX]]]:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.fresh_present owner _ tokens last Order Present.
 have [Valid _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices owner states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices owner states tokens stores History) _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root before).
 change(EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)= ~~is_zero(Store.acc(8009%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)))in Valid.
 rewrite Live in Valid.
 destruct(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)as[writer|]eqn:Slot;last discriminate Valid.
 have [_ [Bound Rest]]:=Order. rewrite Slot in Bound.
 have Capture:=DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb choices _ _ _ _ before Issue Live.
 have [_ FlushSame]:=PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal choices _ _ _ _ before.
 exists writer. split;first exact Bound. split;first reflexivity. split.
 - cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite Reset -FlushSame Flush Capture Slot. reflexivity.
 - destruct FU as[ALU|LSU].
   + exact(alu_forward_next_data choices _ _ _ _ _ _ _ before after Issue Live ALU(EXForwardFlushEquality.EXForwardFlushEquality.surviving_capture_ex_flush_clear choices owner states tokens stores older inputs before History Present)).
   + exact(DUTLSUForwardWriteback.DUTLSUForwardWriteback.lsu_issue_forward_to_next_wb_data choices _ _ _ _ _ _ _ before after Issue Live LSU).
Qed.
Print Assumptions selected_surviving_forward.
End DUTSelectedEXForwardValue.
