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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation CSRPortPCProtocol
 CSRPortPCFetchSuffix CSRPortReserved CSRPortGuardShape CSRPortGuardShapeStep CSRPortGuardShapeHistory.
Module CSRPortPCMtvec.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCProtocol.CSRPortPCProtocol CSRPortGuardShapeHistory.CSRPortGuardShapeHistory
 CSRPortGuardShapeStep.CSRPortGuardShapeStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma masked a:CSRPortGuardShape.CSRPortGuardShape.shape CSRPortReserved.CSRPortReserved.vec_mask a ->
 nth false a 1=false.
Proof.
 move=> [_ [[|p [|q r]] [Sz ->]]];try discriminate.
 by rewrite /CSRPortReserved.CSRPortReserved.vec_mask !andB_cons andbF.
Qed.
Theorem actual choices inputs start xs final u past:
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final (u::past) ->
 nth false (Store.acc 19340%num u) 1=false.
Proof.
 move=> Init Log.
 have [p [prev [i [uv [Tail [U [_ Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Trace:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.run _ _ _ _ _ Tail.
 have Prev:=remainder choices p 0 start (initial _ _ _ Init) prev Trace.
 subst u. apply masked. exact (proj1 (proj2 (step _ _ _ _ _ Prev Eval) _ (view_root uv))).
Qed.
Print Assumptions actual.
End CSRPortPCMtvec.
