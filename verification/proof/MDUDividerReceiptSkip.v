From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerLog2HistoryBounds MDUDividerRequestMagnitudes MDUDividerSkipMath.
Module MDUDividerReceiptSkip.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module D:=MDUDividerRequestData.MDUDividerRequestData.
Module M:=MDUDividerLog2Math.MDUDividerLog2Math.
Module H:=MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.
Module A:=MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.
Module S:=MDUDividerSkipMath.MDUDividerSkipMath.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition dividend_log req:=M.index 7(Store.acc 44872%num(G.launch req)).
Definition divisor_log req:=M.index 6(Store.acc 44874%num(G.launch req)).
Definition skip req:=S.skip(dividend_log req)(divisor_log req).
Theorem current_logs choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 H.dividend_log(L.lane_store view)=dividend_log req /\
 H.divisor_log(L.lane_store view)=divisor_log req.
Proof.
 move=>Ghost Current.
 have Facts:=H.actual_logs choices k states tokens stores previous inputs view(G.projects choices k states tokens stores current Ghost).
 have[_[_[Divisor Dividend]]]:=D.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 have[Born At]:=G.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History BirthFacts]]]]]]]].
 have Launch:=proj1(proj2 BirthFacts).
 have AWidth:=MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.twice_width launch_view.
 have BWidth:=MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.absolute_width launch_view.
 rewrite Launch in Dividend,Divisor.
 rewrite(P.fit_at_width 65 _ AWidth)in Dividend.
 rewrite(P.fit_at_width 64 _ BWidth)in Divisor.
 split.
 - rewrite(@H.dividend_index(L.lane_store view)Facts)Dividend.
   unfold dividend_log. by rewrite Launch.
 - rewrite(@H.divisor_index(L.lane_store view)Facts)Divisor.
   unfold divisor_log. by rewrite Launch.
Qed.
Theorem receipt_bounds choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 (0<=dividend_log req<=64)%Z /\(0<=divisor_log req<=63)%Z /\
 (2*A.dividend req<2^(dividend_log req+1))%Z /\
 ((0<A.divisor req)%Z ->(2^divisor_log req<=A.divisor req)%Z).
Proof.
 move=>Ghost Current.
 have Facts:=H.actual_logs choices k states tokens stores previous inputs view(G.projects choices k states tokens stores current Ghost).
 have[LA LB]:=current_logs choices k states tokens stores current previous inputs view req Ghost Current.
 have[BM AM]:=A.history_magnitudes choices k states tokens stores current previous inputs view req Ghost Current.
 have AR:=@H.dividend_range(L.lane_store view)Facts.
 have BR:=@H.divisor_range(L.lane_store view)Facts.
 have AU:=@H.dividend_upper(L.lane_store view)Facts.
 rewrite LA in AR,AU. rewrite LB in BR.
 rewrite AM in AU.
 split;first exact AR. split;first exact BR. split;first exact AU.
 move=>Positive.
 have CurrentPositive:(0<to_Zpos(Store.acc 44501%num(L.lane_store view)))%Z by rewrite BM.
 have BL:=@H.divisor_lower(L.lane_store view)Facts CurrentPositive.
 by rewrite LB BM in BL.
Qed.
Theorem skip_range choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->(0<=skip req<=63)%Z.
Proof.
 move=>Ghost Current.
 have[LA[LB Rest]]:=receipt_bounds choices k states tokens stores current previous inputs view req Ghost Current.
 exact(proj1(S.skip_bounds(dividend_log req)(divisor_log req)LA(proj1 LB))).
Qed.
Theorem initial_high_bound choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->(0<A.divisor req)%Z ->
 (0<=(2*A.dividend req*2^skip req)/2^64<2*A.divisor req)%Z.
Proof.
 move=>Ghost Current Positive.
 have[LA[LB[AU BL]]]:=receipt_bounds choices k states tokens stores current previous inputs view req Ghost Current.
 have[Born At]:=G.history_sources choices k states tokens stores current Ghost req Current.
 have[DividendBounds DivisorBounds]:=A.born_bounds choices req Born.
 exact(S.initial_high_bound(A.dividend req)(A.divisor req)(dividend_log req)(divisor_log req)(proj1 DividendBounds)Positive LA(proj1 LB)AU(BL Positive)).
Qed.
Print Assumptions current_logs.
Print Assumptions receipt_bounds.
Print Assumptions skip_range.
Print Assumptions initial_high_bound.
End MDUDividerReceiptSkip.
