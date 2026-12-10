From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedReceiptRunSlim LoadSynchronizedReceiptExecution DUTMemoryReportWidthOwnerExecution LoRunPrefixSamples ActualFlatEdgeView ActualRegisterLane.
Module IMNoExceptionMemoryReachedPoint.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module MR:=DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.
Module Sync:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts lo_module_0_ports R.eval_module.
(* Recover the exact successful prefix already present in the old reached
   predicate. This does not join independently chosen histories by an id. *)
Theorem recover choices inputs initial id source:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 MR.reached choices initial(Prefix.samples inputs)id source ->
 exists current records,S.execution choices initial(Prefix.samples inputs)current records /\
 P.cycle choices current=id /\source=A.lane_store(P.actual choices current).
Proof.
 move=>Init[prefix[future[states[state[Whole[Length[Run[Root Source]]]]]]]].
 destruct prefix as[|sample samples];first discriminate Length.
 have[current[records[Execution[State Cycle]]]]:=Sync.execute_prefix choices inputs initial sample samples future states Whole Init Run.
 have CurrentRoot:=V.view_root(P.actual choices current).
 have RootLookup:=f_equal(fun actual_states=>C.state_at[::]actual_states)State.
 have Same:V.view_state(P.actual choices current)=state.
 { have Equal:Some(V.view_state(P.actual choices current))=Some state:=
     Logic.eq_trans(Logic.eq_sym CurrentRoot)(Logic.eq_trans RootLookup Root).
   injection Equal as Underlying. exact Underlying. }
 have Size:size samples=id:=@Nat.succ_inj(size samples)id Length.
 exists current,records. split;first exact Execution. split;first by rewrite Cycle Size.
 change(source=C.current_values(V.view_state(P.actual choices current))).
 by rewrite Source Same.
Qed.
End IMNoExceptionMemoryReachedPoint.
Print Assumptions IMNoExceptionMemoryReachedPoint.recover.
