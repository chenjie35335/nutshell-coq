From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerLog2ActualTop65 MDUDividerDivisorWidth.
Module MDUDividerLog2HistoryBounds.




Definition dividend_log store:=to_Zpos(Store.acc 44556%num store).
Definition divisor_log store:=to_Zpos(Store.acc 44717%num store).
Record log_facts store:Prop:={
 dividend_index:dividend_log store=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 7(Store.acc 44499%num store);
 divisor_index:divisor_log store=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 6(Store.acc 44501%num store);
 dividend_range:(0<=dividend_log store<=64)%Z;
 divisor_range:(0<=divisor_log store<=63)%Z;
 dividend_upper:(to_Zpos(Store.acc 44499%num store)<2^(dividend_log store+1))%Z;
 divisor_lower:(0<to_Zpos(Store.acc 44501%num store))%Z ->
   (2^divisor_log store<=to_Zpos(Store.acc 44501%num store))%Z
}.
Theorem actual_logs choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 log_facts(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>History.
 have[AT[AW AI]]:=MDUDividerLog2ActualTop65.MDUDividerLog2ActualTop65.actual_top65 choices k states tokens stores previous inputs view History.
 have[BT[BW BI]]:=MDUDividerLog2ActualTrees.MDUDividerLog2ActualTrees.branch_44717 view.
 have AWidth:=MDUDividerDividendWidth.MDUDividerDividendWidth.history_width choices k states tokens stores History previous inputs view.
 have BWidth:=MDUDividerDivisorWidth.MDUDividerDivisorWidth.history_width choices k states tokens stores History previous inputs view.
 have AValue:=NutProof.MDUDividerLog2Top65Math.MDUDividerLog2Top65Math.value65(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))AWidth.
 have BValue:NutProof.MDUDividerLog2Math.MDUDividerLog2Math.value 6(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=to_Zpos(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { unfold NutProof.MDUDividerLog2Math.MDUDividerLog2Math.value,NutProof.MDUDividerLog2Math.MDUDividerLog2Math.normalized. change(to_Zpos(low 64(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=to_Zpos(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
   by rewrite -BWidth low_size. }
 constructor;unfold dividend_log,divisor_log.
 - exact AI.
 - exact BI.
 - rewrite AI. exact(NutProof.MDUDividerLog2Top65Math.MDUDividerLog2Top65Math.top65_range _ AWidth).
 - rewrite BI. have Bound:=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.tree_index_range 6(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   change(0<=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 6(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))<64)%Z in Bound. lia.
 - rewrite AI. have Bound:=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.tree_upper_bound 7(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   by rewrite AValue in Bound.
 - move=>Positive. rewrite BI.
   have Pos:(0<NutProof.MDUDividerLog2Math.MDUDividerLog2Math.value 6(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))%Z by rewrite BValue.
   have Bound:=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.tree_lower_bound 6(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))Pos.
   by rewrite BValue in Bound.
Qed.
Print Assumptions actual_logs.
End MDUDividerLog2HistoryBounds.
