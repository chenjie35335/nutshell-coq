From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerRequestData MDUDividerPortTransport MDUDividerAbsoluteValue ParameterizedRFTransitionCone.
Module MDUDividerRequestZero.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module D:=MDUDividerRequestData.MDUDividerRequestData.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Theorem divisor_zero_iff choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 (Store.acc 44501%num(L.lane_store view)=zeros 64 <->Store.acc 44388%num(L.lane_store view)=zeros 64).
Proof.
 move=>Ghost Current.
 have[_[_[Divisor _]]]:=D.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 have[_[Port _]]:=MDUDividerPortTransport.MDUDividerPortTransport.same_receipt_ports choices k states tokens stores current previous inputs view req Ghost Current.
 have[Born _]:=G.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts).
 rewrite Launch in Divisor,Port.
 rewrite Divisor -Port(P.fit_at_width 64 _ (MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.absolute_width launch_view)).
 exact(MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.absolute_zero launch_view).
Qed.
Print Assumptions divisor_zero_iff.
End MDUDividerRequestZero.
