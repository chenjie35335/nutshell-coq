From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerRequestZero MDUDividerDividendAbsoluteValue MDUDividerDivisorWidth.
Module MDUDividerRequestMagnitudes.







Definition dividend req:=to_Zpos(Store.acc 44873%num(NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)).
Definition divisor req:=to_Zpos(Store.acc 44874%num(NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)).
Theorem history_magnitudes choices k states tokens stores current previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 to_Zpos(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=divisor req /\
 to_Zpos(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=(2*dividend req)%Z.
Proof.
 move=>Ghost Current.
 have[_[_[Divisor Dividend]]]:=NutProof.MDUDividerRequestData.MDUDividerRequestData.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 have[Born _]:=NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts).
 unfold divisor,dividend. rewrite Launch in Divisor,Dividend|-*.
 split.
 - by rewrite Divisor(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (NutProof.MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.absolute_width launch_view)).
 - rewrite Dividend(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 65 _ (NutProof.MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.twice_width launch_view)). exact(NutProof.MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.twice_integer launch_view).
Qed.
Theorem born_bounds choices req:
 NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.born choices req ->(0<=dividend req<2^64)%Z /\(0<=divisor req<2^64)%Z.
Proof.
 move=>Born. destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts). unfold divisor,dividend. rewrite Launch.
 have ABound:=to_Zpos_bounded(Store.acc 44873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store launch_view)).
 have BBound:=to_Zpos_bounded(Store.acc 44874%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store launch_view)).
 rewrite(NutProof.MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.absolute_width launch_view)in ABound. rewrite(NutProof.MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.absolute_width launch_view)in BBound.
 split;split;try assumption;apply to_Zpos_ge0.
Qed.
Theorem divisor_zero_port choices k states tokens stores current previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 (divisor req=0%Z <->Store.acc 44388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64).
Proof.
 move=>Ghost Current.
 have[Divisor Dividend]:=history_magnitudes choices k states tokens stores current previous inputs view req Ghost Current.
 have Width:=MDUDividerDivisorWidth.MDUDividerDivisorWidth.history_width choices k states tokens stores(NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k states tokens stores current Ghost)previous inputs view.
 have Bits:(divisor req=0%Z <->Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64).
 { split.
   - move=>Zero. have Value:to_Zpos(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=0%Z by rewrite Divisor Zero.
     have Word:=to_Zpos0 Value. by rewrite Width in Word.
   - move=>Zero. rewrite -Divisor Zero to_Zpos_zeros. reflexivity. }
 have Other:=MDUDividerRequestZero.MDUDividerRequestZero.divisor_zero_iff choices k states tokens stores current previous inputs view req Ghost Current.
 tauto.
Qed.
Print Assumptions history_magnitudes.
Print Assumptions born_bounds.
Print Assumptions divisor_zero_port.
End MDUDividerRequestMagnitudes.
