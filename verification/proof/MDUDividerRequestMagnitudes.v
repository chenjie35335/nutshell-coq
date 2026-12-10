From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerRequestZero MDUDividerDividendAbsoluteValue MDUDividerDivisorWidth.
Module MDUDividerRequestMagnitudes.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module D:=MDUDividerRequestData.MDUDividerRequestData.
Module A:=MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.
Module B:=MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition dividend req:=to_Zpos(Store.acc 44873%num(G.launch req)).
Definition divisor req:=to_Zpos(Store.acc 44874%num(G.launch req)).
Theorem history_magnitudes choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 to_Zpos(Store.acc 44501%num(L.lane_store view))=divisor req /\
 to_Zpos(Store.acc 44499%num(L.lane_store view))=(2*dividend req)%Z.
Proof.
 move=>Ghost Current.
 have[_[_[Divisor Dividend]]]:=D.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 have[Born _]:=G.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts).
 unfold divisor,dividend. rewrite Launch in Divisor,Dividend|-*.
 split.
 - by rewrite Divisor(P.fit_at_width 64 _ (B.absolute_width launch_view)).
 - rewrite Dividend(P.fit_at_width 65 _ (A.twice_width launch_view)). exact(A.twice_integer launch_view).
Qed.
Theorem born_bounds choices req:
 G.born choices req ->(0<=dividend req<2^64)%Z /\(0<=divisor req<2^64)%Z.
Proof.
 move=>Born. destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts). unfold divisor,dividend. rewrite Launch.
 have ABound:=to_Zpos_bounded(Store.acc 44873%num(L.lane_store launch_view)).
 have BBound:=to_Zpos_bounded(Store.acc 44874%num(L.lane_store launch_view)).
 rewrite(A.absolute_width launch_view)in ABound. rewrite(B.absolute_width launch_view)in BBound.
 split;split;try assumption;apply to_Zpos_ge0.
Qed.
Theorem divisor_zero_port choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 (divisor req=0%Z <->Store.acc 44388%num(L.lane_store view)=zeros 64).
Proof.
 move=>Ghost Current.
 have[Divisor Dividend]:=history_magnitudes choices k states tokens stores current previous inputs view req Ghost Current.
 have Width:=MDUDividerDivisorWidth.MDUDividerDivisorWidth.history_width choices k states tokens stores(G.projects choices k states tokens stores current Ghost)previous inputs view.
 have Bits:(divisor req=0%Z <->Store.acc 44501%num(L.lane_store view)=zeros 64).
 { split.
   - move=>Zero. have Value:to_Zpos(Store.acc 44501%num(L.lane_store view))=0%Z by rewrite Divisor Zero.
     have Word:=to_Zpos0 Value. by rewrite Width in Word.
   - move=>Zero. rewrite -Divisor Zero to_Zpos_zeros. reflexivity. }
 have Other:=MDUDividerRequestZero.MDUDividerRequestZero.divisor_zero_iff choices k states tokens stores current previous inputs view req Ghost Current.
 tauto.
Qed.
Print Assumptions history_magnitudes.
Print Assumptions born_bounds.
Print Assumptions divisor_zero_port.
End MDUDividerRequestMagnitudes.
