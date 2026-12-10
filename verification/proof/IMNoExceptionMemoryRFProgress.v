From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMActualAllLoadsRFProgress IMNoExceptionMemoryReachedPoint MemoryActualRFStoreTransport.
Module IMNoExceptionMemoryRFProgress.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module G:=IMActualAllLoadsRFProgress.IMActualAllLoadsRFProgress.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module MR:=DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
(* An actual PC obligation is returned positively, never ruled out by a
   new environment predicate. This intermediate theorem is not an original
   memory assertion endpoint. *)
Theorem reached_relation choices inputs initial id older edge_inputs states
 (view:V.edge_view choices(F.Cycle id)older edge_inputs states):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(Prefix.samples inputs) ->
 G.div_admissible choices inputs initial ->
 MR.reached choices initial(Prefix.samples inputs)id(A.lane_store view) ->
 (is_zero(Store.acc 1297%num(A.lane_store view))=true ->RF.state_relation(V.view_state view)) \/
 exists current records,S.execution choices initial(Prefix.samples inputs)current records /\
 P.cycle choices current=id /\A.lane_store view=A.lane_store(P.actual choices current) /\
 G.pending_prefix choices initial(Prefix.samples inputs)current.
Proof.
 move=>Init Along Domain DivBoundary Reached.
 have[current[records[Execution[Cycle Source]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial id(A.lane_store view)Init Reached.
 have[events[Ledger Cases]]:=G.execution_relation choices inputs initial Init Along Domain DivBoundary current records Execution.
 destruct Cases as[Related|Pending].
 - left. move=>Reset.
   have Clear:is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true by rewrite -Source.
   exact(MemoryActualRFStoreTransport.MemoryActualRFStoreTransport.transport(P.actual choices current)view(Logic.eq_sym Source)(Related Clear)).
 - right. exists current,records. exact(conj Execution(conj Cycle(conj Source Pending))).
Qed.
End IMNoExceptionMemoryRFProgress.
Print Assumptions IMNoExceptionMemoryRFProgress.reached_relation.
