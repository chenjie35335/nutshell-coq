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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct
 RFPortCSRHistory RFPortJointPCControls CSRPortHistoryExtras CSRPortQueueRead CSRPortQueuePush
 RFPortCSRRight RFPortJointBus RFPortLoadHistoryIssue PCPortQueue.
Module CSRPortPCOffsetHistory.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Lemma path:chain S.table S.base regs 64 76074%num 7570%num [::23510;94104].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition direct issue :=Store.acc 8502%num issue=[::true] /\ Store.acc 8498%num issue=zeros 5.
Theorem actual choices start xs final x past issue f pkt p:
 RFObservation.logged choices start xs final (x::past) ->
 RFCSRIssue.issued past=Some issue -> RFCSRPush.issued f past=Some (pkt,p) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 Store.acc 76074%num x=low 64 (decoded Immediate p pkt) /\
 (direct issue ->Store.acc 76116%num x=low 64 (decoded Immediate p pkt)).
Proof.
 move=> Log Issued Push Index.
 have [q [prev [j [v [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have A:Store.acc 8488%num issue=decoded Immediate p pkt:=
   RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Index _ _ Tail Immediate.
 subst x. have Snap:=ActualEdgeSnapshot.snap v.
 have H:=RFLoadIssue.history choices start _ _ Issued _ _ _ _ _ v Tail.
 split.
 - unfold RFLoadIssue.held, RFLoadIssue.fresh, lane_store in H.
   unfold lane_store. by rewrite (path_value Snap _ _ _ _ path) H A fit_uint_low.
 move=> [Kind Zero].
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _ (RFJointPCControls.member _ _ Issued) _ _ Tail.
 have K:Store.acc 8925%num issue=low 64 (Store.acc 8488%num issue).
 { rewrite -Same in Kind Zero |- *. exact (RFCSRRight.immediate snap Kind Zero). }
 have Fwd:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Tail RFCSRIssue.G.Right.
 change (Store.acc 8355%num (lane_store v)=C.fit (Fuint 64) (Store.acc 8925%num issue)) in Fwd.
 have Cut:Store.acc 76116%num (lane_store v)=low 64 (Store.acc 8355%num (lane_store v)):=RFJointBus.value Snap false true.
 by rewrite Cut Fwd K A fit_uint_low !(low_low _ (leqnn 64)).
Qed.
Print Assumptions actual.
End CSRPortPCOffsetHistory.
