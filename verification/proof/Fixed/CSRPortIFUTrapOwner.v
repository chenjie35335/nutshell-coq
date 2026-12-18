From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortOpcode CSRPortPattern CSRPortDecoderPaths CSRPortNonzero CSRPortQueueRead
 CSRPortQueuePush CSRPortIssueRegisters CSRPortIssueCapture CSRPortLoggedIssue
 RFPortObservation RFPortCSRHistory EventPortSignals CSRPortHistoryExtras RFPortProduct.
From NutFixed Require Import DUTAdd64Cone CSRPortEventClear CSRPortEventTrace CSRPortDecoderOverride CSRPortDecoderFault.
From NutFixed Require Import PCPortQueue CSRPortQueueCursor CSRPortEventPacket.
Module CSRPortIFUTrapOwner.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortEventTrace.CSRPortEventTrace.
Lemma position choices init start xs states past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states past ->
 forall issue,RFCSRIssue.issued past=Some issue ->Store.acc 312%num issue=PCPortQueue.PCPortQueue.index (slot_at issue).
Proof.
 move=> Init Log. induction Log as [|pre prev prior i next0 st Log IH Eval Root];move=>issue;first discriminate.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have Same:=Some_inj Root. subst st.
 change (RFCSRIssue.issued (lane_store v::prior)=Some issue -> Store.acc 312%num issue=PCPortQueue.PCPortQueue.index (slot_at issue)).
 cbn [RFCSRIssue.issued].
 case En:(is_zero (Store.acc 8924%num (lane_store v)));first exact (IH issue).
 move=> H. have Eq:=Some_inj H. subst issue.
 have [f Pos]:=CSRPortQueueCursor.CSRPortQueueCursor.cursor _ _ _ _ Init _ _ _ _ v (execution _ _ _ _ _ Log).
 by rewrite (positioned _ _ Pos).
Qed.
Theorem source choices init start xs states past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states past ->
 forall phase sample final (v:edge_view choices phase states sample final) pkt p,
 origin past=Some (pkt,p) ->
 Store.acc 8367%num (lane_store v)=C.fit (Fuint 3) (decoded FunctionalUnit p pkt).
Proof.
 move=> Init Log phase sample final v pkt p. unfold origin.
 case Issued:(RFCSRIssue.issued past)=>[issue|];last discriminate.
 move=> Push. have Pos:=position _ _ _ _ _ _ Init Log _ Issued.
 have Fields:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Pos _ _ Log.
 have Fnc:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Log Unit.
 change (Store.acc 8367%num (lane_store v)=C.fit (Fuint 3) (Store.acc (output FunctionalUnit) issue)) in Fnc.
 by rewrite Fnc (Fields FunctionalUnit).
Qed.
Print Assumptions source.
End CSRPortIFUTrapOwner.
