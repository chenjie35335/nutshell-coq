From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerLog2HistoryBounds MDUDividerRequestMagnitudes MDUDividerSkipMath.
Module MDUDividerReceiptSkip.









Definition dividend_log req:=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 7(Store.acc 44872%num(NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)).
Definition divisor_log req:=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 6(Store.acc 44874%num(NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)).
Definition skip req:=NutProof.MDUDividerSkipMath.MDUDividerSkipMath.skip(dividend_log req)(divisor_log req).
Theorem current_logs choices k states tokens stores current previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 NutProof.MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.dividend_log(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=dividend_log req /\
 NutProof.MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.divisor_log(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=divisor_log req.
Proof.
 move=>Ghost Current.
 have Facts:=NutProof.MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.actual_logs choices k states tokens stores previous inputs view(NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k states tokens stores current Ghost).
 have[_[_[Divisor Dividend]]]:=NutProof.MDUDividerRequestData.MDUDividerRequestData.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 have[Born At]:=NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History BirthFacts]]]]]]]].
 have Launch:=proj1(proj2 BirthFacts).
 have AWidth:=MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.twice_width launch_view.
 have BWidth:=MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.absolute_width launch_view.
 rewrite Launch in Dividend,Divisor.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 65 _ AWidth)in Dividend.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ BWidth)in Divisor.
 split.
 - rewrite(@NutProof.MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.dividend_index(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Facts)Dividend.
   unfold dividend_log. by rewrite Launch.
 - rewrite(@NutProof.MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.divisor_index(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Facts)Divisor.
   unfold divisor_log. by rewrite Launch.
Qed.
Theorem receipt_bounds choices k states tokens stores current previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 (0<=dividend_log req<=64)%Z /\(0<=divisor_log req<=63)%Z /\
 (2*NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req<2^(dividend_log req+1))%Z /\
 ((0<NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z ->(2^divisor_log req<=NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z).
Proof.
 move=>Ghost Current.
 have Facts:=NutProof.MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.actual_logs choices k states tokens stores previous inputs view(NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k states tokens stores current Ghost).
 have[LA LB]:=current_logs choices k states tokens stores current previous inputs view req Ghost Current.
 have[BM AM]:=NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.history_magnitudes choices k states tokens stores current previous inputs view req Ghost Current.
 have AR:=@NutProof.MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.dividend_range(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Facts.
 have BR:=@NutProof.MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.divisor_range(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Facts.
 have AU:=@NutProof.MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.dividend_upper(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Facts.
 rewrite LA in AR,AU. rewrite LB in BR.
 rewrite AM in AU.
 split;first exact AR. split;first exact BR. split;first exact AU.
 move=>Positive.
 have CurrentPositive:(0<to_Zpos(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))%Z by rewrite BM.
 have BL:=@NutProof.MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.divisor_lower(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Facts CurrentPositive.
 by rewrite LB BM in BL.
Qed.
Theorem skip_range choices k states tokens stores current previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->(0<=skip req<=63)%Z.
Proof.
 move=>Ghost Current.
 have[LA[LB Rest]]:=receipt_bounds choices k states tokens stores current previous inputs view req Ghost Current.
 exact(proj1(NutProof.MDUDividerSkipMath.MDUDividerSkipMath.skip_bounds(dividend_log req)(divisor_log req)LA(proj1 LB))).
Qed.
Theorem initial_high_bound choices k states tokens stores current previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->(0<NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z ->
 (0<=(2*NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req*2^skip req)/2^64<2*NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z.
Proof.
 move=>Ghost Current Positive.
 have[LA[LB[AU BL]]]:=receipt_bounds choices k states tokens stores current previous inputs view req Ghost Current.
 have[Born At]:=NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores current Ghost req Current.
 have[DividendBounds DivisorBounds]:=NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.born_bounds choices req Born.
 exact(NutProof.MDUDividerSkipMath.MDUDividerSkipMath.initial_high_bound(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(dividend_log req)(divisor_log req)(proj1 DividendBounds)Positive LA(proj1 LB)AU(BL Positive)).
Qed.
Print Assumptions current_logs.
Print Assumptions receipt_bounds.
Print Assumptions skip_range.
Print Assumptions initial_high_bound.
End MDUDividerReceiptSkip.
