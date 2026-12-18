From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct RFPortCSRHistory
 CSRPortHistoryExtras CSRPortQueueRead CSRPortQueuePush CSRPortDecoderPaths EventPortSignals EventPortDelay PCPortQueue.
Module CSRPortPCOffsetWord.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Edges.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Theorem actual {ph ss st te} (snap:S.snapshot choices ph ss st te) start xs past issue f p:
 let pkt:=C.current_values st in
 RFObservation.logged choices start xs older past ->
 RFCSRIssue.issued past=Some issue ->RFCSRPush.issued f past=Some (pkt,p) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 is_zero (Store.acc 11610%num z)=false -> is_zero (Store.acc 75730%num z)=false ->
 Store.acc 19145%num z=low 32 (Store.acc (CSRPortDecoderPaths.CSRPortDecoderPaths.word p) pkt).
Proof.
 move=> pkt Log Issued Push Id Live Normal.
 have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v w u Live.
 have Clock:=proj2 (EventPortDelay.EventPortDelay.instruction v w u Fire).
 have Ref:=EventPortSignals.EventPortSignals.instruction (ActualEdgeSnapshot.snap u) Live Normal.
 have Inst:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Id _ _ Log Instruction.
 unfold pkt in Inst. rewrite (CSRPortDecoderPaths.CSRPortDecoderPaths.word_value snap p) in Inst.
 change (Store.acc 8978%num issue=C.fit (Fuint 64)
    (Store.acc (CSRPortDecoderPaths.CSRPortDecoderPaths.word p) pkt)) in Inst.
 have Link:Store.acc 8408%num x=C.fit (Fuint 64) (Store.acc 8978%num issue):=
   RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Log RFCSRIssue.G.Inst.
 unfold lane_store in Clock,Link |- *.
 by rewrite Ref Clock Link Inst !fit_idempotent -(@low_as_extract 32 _ (Logic.eq_refl true))
   !fit_uint_low (low_low _ (leqnn 32)) (low_low _ (Logic.eq_refl true:32<=64)).
Qed.
End Edges.
Print Assumptions actual.
End CSRPortPCOffsetWord.
