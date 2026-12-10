From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require PipelineRawNoWriteStep EXWriteEnableHistory EXMemoryReportJointWitness EXFunctionHistory.
Module WBRecordedNoWrite.
Theorem same_history_wb_no_write choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner issue:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc 8333%num issue=[::false] ->Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Slot At Kind.
 destruct History as
 [initial_inputs initial k first_inputs first_states first_view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores before after History Evaluate].
 - discriminate Slot.
 - cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in Slot.
   case Gate:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))&&is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))&&~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))in Slot;last discriminate Slot.
   have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_ex_bound choices k s0 tokens stores owner History Slot.
   rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k _ stores owner Bound)in At.
   have Raw:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices k s0 tokens stores History(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)owner Slot.
   rewrite At in Raw. change(Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8333%num issue))in Raw. rewrite Kind in Raw.
   have NoWrite:=PipelineRawNoWriteStep.PipelineRawNoWriteStep.next_no_physical_write choices _ _ _ _ _ _ _ before after Raw.
   have Same:ActualFlatEdgeView.ActualFlatEdgeView.view_state view=ActualFlatEdgeView.ActualFlatEdgeView.view_state after.
   { have One:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. have Two:=ActualFlatEdgeView.ActualFlatEdgeView.view_root after. rewrite One in Two. exact(Some_inj Two). }
   change(Store.acc 8029%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false]). rewrite Same. exact NoWrite.
Qed.
Print Assumptions same_history_wb_no_write.
End WBRecordedNoWrite.
