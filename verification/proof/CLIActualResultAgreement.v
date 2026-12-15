From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require LUIActualResultAgreement ReferenceCLIResultAlias.
Module CLIActualResultAgreement.



Theorem actual_result choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)
 refphase refprevious refinputs refstates(refview:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 ->
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store refview) ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 26675%num(ActualRegisterLane.ActualRegisterLane.lane_store refview)).
Proof.
 move=>Function Left Right.
 have Agree:=LUIActualResultAgreement.LUIActualResultAgreement.actual_result choices k states tokens stores History previous inputs view _ _ _ _ refview Function Left Right.
 have Old:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value refview(243,6)34047%num 23896%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 refview 23896%num Logic.eq_refl).
 rewrite Old !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Agree.
 rewrite(ReferenceCLIResultAlias.ReferenceCLIResultAlias.actual_result refview)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 exact Agree.
Qed.
End CLIActualResultAgreement.
