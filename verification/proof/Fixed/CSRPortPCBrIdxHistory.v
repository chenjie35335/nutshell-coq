From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution RFPortObservation RFPortProduct RFPortJointPCFetch
 DUTFrontendPipelineHistory FrontendPCTransport CSRPortPCBrIdxStore CSRPortPCBrIdxCapture.
From NutFixed Require Import CSRPortPCRegisters CSRPortPCCapture RFPortCSRHistory
 CSRPortPCForecast CSRPortPCForecastTransport CSRPortPCBrIdxFront.
Module CSRPortPCBrIdxHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFObservation RFJointPCFetch
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma history choices initial past issue :
 RFCSRIssue.issued past=Some issue ->
 forall xs states phase sample final (v:edge_view choices phase states sample final),
 logged choices initial xs states past ->
 Store.acc 76079%num (lane_store v)=C.fit (Fuint 4) (Store.acc 8944%num issue) /\
 Store.acc 8406%num (lane_store v)=C.fit (Fuint 39) (Store.acc 8976%num issue).
Proof.
 induction past as [|s ss IH];first discriminate.
 cbn [RFCSRIssue.issued].
 case Pulse:(is_zero (Store.acc 8924%num s))=> Eq xs states phase sample final v Log;
 have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;subst s;
 have B:=CSRPortPCBrIdxCapture.CSRPortPCBrIdxCapture.step w v CSRPortPCBrIdxStore.CSRPortPCBrIdxStore.Out;
 have P:=CSRPortPCCapture.CSRPortPCCapture.step w v CSRPortPCRegisters.CSRPortPCRegisters.Predicted;
 unfold CSRPortPCBrIdxCapture.CSRPortPCBrIdxCapture.captured in B;
 unfold CSRPortPCCapture.CSRPortPCCapture.captured in P;
 cbn [CSRPortPCBrIdxStore.CSRPortPCBrIdxStore.enable] in B;
 cbn [CSRPortPCRegisters.CSRPortPCRegisters.enable] in P;
 rewrite Pulse in B P.
 - have [D E]:=IH Eq _ _ _ _ _ w Tail.
   exact (conj (Logic.eq_trans B D) (Logic.eq_trans P E)).
 - injection Eq as X. subst issue. exact (conj B P).
Qed.
Lemma intake choices initial pre post pkt src n :
 walk pre=Some (n,src) ->
 forall xs states,logged choices initial xs states (post++pkt::pre) ->
 Store.acc 3354%num pkt=C.fit (Fuint 4) (Store.acc 82687%num src) /\
 Store.acc 3386%num pkt=C.fit (Fuint 39) (Store.acc 86766%num src).
Proof.
 move=> At. induction post as [|p ps IH];move=> xs states Log;
 have [prefix [prev [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 - subst pkt. split.
   + exact (CSRPortPCBrIdxFront.CSRPortPCBrIdxFront.forecast _ _ _ _ _ _ _ _ w Tail _ _ At).
   by rewrite (CSRPortPCForecastTransport.CSRPortPCForecastTransport.decoder_input_pc w)
    (CSRPortPCForecast.CSRPortPCForecast.forecast _ _ _ _ _ _ _ _ w Tail _ _ At) fit_idempotent.
 - exact (IH _ _ Tail).
Qed.
Print Assumptions history.
Print Assumptions intake.
End CSRPortPCBrIdxHistory.
