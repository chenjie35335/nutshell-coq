From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutFixed Require RFPortJointDivLog2ActualTop65.
From NutFixed Require Import FixedNutCoreModel TLBExecution.
Module RFPortJointDivLog2HistoryBounds.




Definition dividend_log store:=to_Zpos(Store.acc 79771%num store).
Definition divisor_log store:=to_Zpos(Store.acc 79932%num store).
Record log_facts store:Prop:={
 dividend_index:dividend_log store=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 7(Store.acc 79714%num store);
 divisor_index:divisor_log store=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 6(Store.acc 79716%num store);
 dividend_range:(0<=dividend_log store<=64)%Z;
 divisor_range:(0<=divisor_log store<=63)%Z;
 dividend_upper:(to_Zpos(Store.acc 79714%num store)<2^(dividend_log store+1))%Z;
 divisor_lower:(0<to_Zpos(Store.acc 79716%num store))%Z ->
   (2^divisor_log store<=to_Zpos(Store.acc 79716%num store))%Z
}.
Theorem actual_logs choices phase states previous inputs
 (view:TLBExecution.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (size(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)) = 65 /\ size(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view)) = 64) ->
 log_facts(TLBExecution.ActualRegisterLane.lane_store view).
Proof.
 move=>History.
 have[AT[AW AI]]:=RFPortJointDivLog2ActualTop65.RFPortJointDivLog2ActualTop65.actual_top65 choices phase states previous inputs view History.
 have[BT[BW BI]]:=RFPortJointDivLog2ActualTrees.RFPortJointDivLog2ActualTrees.branch_44717 view.
 have AWidth:=proj1 History.
 have BWidth:=proj2 History.
 have AValue:=NutFixed.RFPortJointDivLog2Top65Math.RFPortJointDivLog2Top65Math.value65(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view))AWidth.
 have BValue:NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.value 6(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view))=to_Zpos(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view)).
 { unfold NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.value,NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.normalized. change(to_Zpos(low 64(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view)))=to_Zpos(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view))).
   by rewrite -BWidth low_size. }
 constructor;unfold dividend_log,divisor_log.
 - exact AI.
 - exact BI.
 - rewrite AI. exact(NutFixed.RFPortJointDivLog2Top65Math.RFPortJointDivLog2Top65Math.top65_range _ AWidth).
 - rewrite BI. have Bound:=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.tree_index_range 6(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view)).
   change(0<=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 6(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view))<64)%Z in Bound. lia.
 - rewrite AI. have Bound:=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.tree_upper_bound 7(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)).
   by rewrite AValue in Bound.
 - move=>Positive. rewrite BI.
   have Pos:(0<NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.value 6(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view)))%Z by rewrite BValue.
   have Bound:=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.tree_lower_bound 6(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view))Pos.
   by rewrite BValue in Bound.
Qed.
Print Assumptions actual_logs.
End RFPortJointDivLog2HistoryBounds.
