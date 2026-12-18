From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution ActualEdgeSnapshot ForwardNodes RFPortLoadHistoryControl RFPortJointAlignFunc LSUIdleHistory
 CSRPortIssueRegisters CSRPortIssueCapture RFPortLoadHistoryIssue RFPortObservation RFPortJointWindow
 MemoryWidthEX MemoryWidthSame MemoryWidthHistory MemoryDataRequest MemoryDataQueueDataFormat.
Module MemoryPayloadHeld.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortIssueRegisters.CSRPortIssueRegisters MemoryWidthInterval.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation fit64:=(C.fit (Fuint 64)).
Local Notation fit39:=(C.fit (Fuint 39)).
Definition base s:=Store.acc 8356%num s.
Definition payload s:=Store.acc 8355%num s.
Definition offset s:=RFLoadIssue.held s.
Definition op s:=Store.acc 8366%num s.
Definition source x q:=
 Store.acc 103%num q=fit39 (LoFirrtl.addB_ext (base x) (offset x)) /\
 forall a b,low 2 (op x)=[::a;b] ->
 Store.acc 95%num q=DUTMemoryStoreFormatData.format a b (payload x).
Section Prefix.
Variables (choices:F.invalid_choices)(inputs:seq (VarOrder.T*seq bits))(start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Lemma edge xs rest prev sample states (v:edge_view choices (F.Cycle (size xs)) prev sample states):
 samples inputs=cat xs rest -> ProtocolRun.execute choices start xs prev ->
 source (lane_store v) (lane_store v).
Proof.
 move=> Split Trace.
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed _ _ _ _ _ _ _ _ v Init Along Split Trace.
 have [Size _]:=MemoryWidthEX.actual _ _ _ _ _ _ _ _ v Init Along Split Trace.
 have snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have L:=path_value snap _ _ _ _ (N.all_list_member _ _ _ _
   CSRPortIssueCapture.CSRPortIssueCapture.paths (listed Left)).
 have D:=path_value snap _ _ _ _ (N.all_list_member _ _ _ _
   CSRPortIssueCapture.CSRPortIssueCapture.paths (listed Right)).
 change (base (lane_store v)=fit64 (Store.acc 7574%num (lane_store v))) in L.
 change (payload (lane_store v)=fit64 (Store.acc 7572%num (lane_store v))) in D.
 split.
 - rewrite L. exact (MemoryDataRequest.MemoryDataRequest.idle_request_address v Idle).
 move=> a b Width. rewrite D.
 exact (DUTMemoryStoreFormatData.idle_format_data v a b Idle (Logic.eq_trans Size Width)).
Qed.
Theorem actual x older q:
 resident x older q -> forall xs state,
 RFObservation.logged choices start xs state (x::older) ->
 forall rest,samples inputs=cat xs rest -> source x q.
Proof.
 move=> H. induction H as [x xs|x y past q Quiet Old IH];move=> path state Log rest Split.
 - have [p [s1 [i [u [Tail [X [Samples _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   subst x path. rewrite -cats1 -catA in Split.
   exact (edge p (i::rest) _ _ _ u Split (MemoryWidthHistory.execute _ _ _ _ _ Tail)).
 have [p [s1 [i [u [Tail [X [Samples _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [r [s0 [j [v [Mid [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 subst path. rewrite -cats1 -catA in Split.
 have Eq:=IH p s1 Tail (i::rest) Split.
 subst x y.
 have T:=(proj1 (CSRPortIssueCapture.CSRPortIssueCapture.locked v u)) Quiet.
 have I:=RFLoadIssue.step v u. rewrite Quiet in I.
 have L:base (lane_store u)=base (lane_store v):=T Left.
 have D:payload (lane_store u)=payload (lane_store v):=T Right.
 have Op:op (lane_store u)=op (lane_store v):=T Func.
 unfold source,offset. rewrite L D Op I. exact Eq.
Qed.
End Prefix.
Print Assumptions actual.
End MemoryPayloadHeld.
