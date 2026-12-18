From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import CSRPortData CSRPortIllegal CSRPortLocal CSRPortALU CSRPortGateWords CSRPortAbsentNodes ActualEdgeSnapshot.
Module CSRPortIFUSatpDenial.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition zero_write (s:Store.t):=
 Store.acc 8367%num s=from_nat 3 3 /\ Store.acc 8409%num s=[::true] /\
 Store.acc 8351%num s=[::false] /\ Store.acc 76037%num s=from_nat 7 1 /\
 Store.acc 76039%num s=zeros 64 /\ Store.acc 78898%num s=from_nat 12 384 /\
 Store.acc 76658%num s=zeros 2.
Lemma decoded s:zero_write s ->
 CSRPortGateWords.CSRPortGateWords.controls s (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.ex_request s))=
 ([::true],[::true],[::false]).
Proof.
 move=> [U [V [K [F0 [W [A P]]]]]].
 rewrite /CSRPortGateWords.CSRPortGateWords.controls /CSRPortALU.CSRPortALU.ex_request U V K F0 W A P.
 reflexivity.
Qed.
Theorem conflict {choices phase states sample final} (v:edge_view choices phase states sample final):
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] states sample false=Some final ->
 zero_write (lane_store v) ->
 Store.acc 78529%num (lane_store v)=[::true] /\ Store.acc 78531%num (lane_store v)=[::true] /\
 active (lane_store v) 78525%num=true.
Proof.
 move=> Eval D.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Good:=CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortLocal.CSRPortLocal.good (view_root v) in Good.
 have Word:=proj1 (proj1 Good).
 have Dec:=decoded _ D.
 have G:=CSRPortGateWords.CSRPortGateWords.actual Snap.
 unfold lane_store in Dec |- *. rewrite Word Dec in G.
 have Pair:=f_equal (@fst (bits*bits) bits) G.
 split;first exact (f_equal (@fst bits bits) Pair).
 split;first exact (f_equal (@snd bits bits) Pair).
 rewrite (CSRPortIllegal.CSRPortIllegal.actual Snap) /CSRPortIllegal.CSRPortIllegal.flag Word Dec.
 by case:(CSRPortAbsentNodes.CSRPortAbsentNodes.absent _).
Qed.
Print Assumptions conflict.
End CSRPortIFUSatpDenial.
