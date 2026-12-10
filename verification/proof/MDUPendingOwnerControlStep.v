From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXWBCheckerTokenStep MDUStallOwner MDUPendingNoFlush MDUSharedFunction MDUMultiplierRecordedControl MDUMultiplierOutputSelection MDUMultiplierIsDivRegister.
Module MDUPendingOwnerControlStep.
Theorem actual_step choices k older i0 s0 i1 s1 tokens stores owner(div:bool)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 ->
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::div] ->
 Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 3 2 /\
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] /\
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::div] /\
 Store.acc 44383%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::div] /\
 Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>History Eval Slot FU Live Div Flush Reset Pending.
 have[Owner[Function[FUheld Rest]]]:=MDUStallOwner.MDUStallOwner.pending_owner_transition choices k older i0 s0 i1 s1 before after tokens FU Live Pending.
 have NextSlot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner by rewrite Owner Reset Flush Slot.
 have NextHistory:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History Eval.
 have NextLive:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.slot_live choices k.+1 s1 _ _ s0 i1 owner after NextHistory NextSlot.
 have SameFunction:Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store before).
 { by rewrite(MDUSharedFunction.MDUSharedFunction.actual_function after)(MDUSharedFunction.MDUSharedFunction.actual_function before)Function. }
 have NextDiv:Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::div] by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.function_same_is_div after before SameFunction)Div.
 have NextPreviousDiv:Store.acc 44383%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::div] by rewrite(MDUMultiplierIsDivRegister.MDUMultiplierIsDivRegister.actual_current choices _ _ _ _ _ _ _ before after)Div MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.fit_bit.
 have[_[_[NextFlush _]]]:=MDUPendingNoFlush.MDUPendingNoFlush.pending_next_empty_no_flush choices _ _ _ _ _ _ _ before after FU Live Pending.
 exact(conj NextSlot(conj(Logic.eq_trans FUheld FU)(conj NextLive(conj NextDiv(conj NextPreviousDiv NextFlush))))).
Qed.
Print Assumptions actual_step.
End MDUPendingOwnerControlStep.
