From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTAdd64Cone.
From NutProof Require DUTAdd64HistoryOutput ReferenceCADDI16SPArithmetic.
Module CADDI16SPActualResultAgreement.
Theorem actual_result choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)
 refphase refprevious refinputs refstates(refview:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 ->
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 14779%num(ActualRegisterLane.ActualRegisterLane.lane_store refview) ->
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi16sp(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store refview)) ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 26350%num(ActualRegisterLane.ActualRegisterLane.lane_store refview)).
Proof.
 move=>Function Left Right.
 have DUT:=DUTAdd64HistoryOutput.DUTAdd64HistoryOutput.actual_output choices k states tokens stores History previous inputs view Function.
 have Ref:=ReferenceCADDI16SPArithmetic.ReferenceCADDI16SPArithmetic.actual_value refview.
 rewrite Ref /ReferenceCADDI16SPArithmetic.ReferenceCADDI16SPArithmetic.calculate !dut_fit_uint_low(low_low _(leqnn 64)).
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!to_Zpos_mod_pow2 DUT Left Right LoFirrtl.to_Zpos_addB_ext.
 rewrite Z.mod_mod;[reflexivity|discriminate].
Qed.
Print Assumptions actual_result.
End CADDI16SPActualResultAgreement.
