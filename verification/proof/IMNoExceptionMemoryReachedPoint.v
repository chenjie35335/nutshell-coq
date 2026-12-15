From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedReceiptRunSlim LoadSynchronizedReceiptExecution DUTMemoryReportWidthOwnerExecution LoRunPrefixSamples ActualFlatEdgeView ActualRegisterLane.
Module IMNoExceptionMemoryReachedPoint.










Local Opaque lo_module_0_stmts lo_module_0_ports firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.
(* Recover the exact successful prefix already present in the old reached
   predicate. This does not join independently chosen histories by an id. *)
Theorem recover choices inputs initial id source:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 exists current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current=id /\source=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
Proof.
 move=>Init[prefix[future[states[state[Whole[Length[Run[Root Source]]]]]]]].
 destruct prefix as[|sample samples];first discriminate Length.
 have[current[records[Execution[State Cycle]]]]:=NutProof.LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample samples future states Whole Init Run.
 have CurrentRoot:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 have RootLookup:=f_equal(fun actual_states=>firrtl.LoCircuit.LoCircuit.state_at[::]actual_states)State.
 have Same:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)=state.
 { have Equal:Some(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=Some state:=
     Logic.eq_trans(Logic.eq_sym CurrentRoot)(Logic.eq_trans RootLookup Root).
   injection Equal as Underlying. exact Underlying. }
 have Size:size samples=id:=@Nat.succ_inj(size samples)id Length.
 exists current,records. split;first exact Execution. split;first by rewrite Cycle Size.
 change(source=firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
 by rewrite Source Same.
Qed.
End IMNoExceptionMemoryReachedPoint.
Print Assumptions IMNoExceptionMemoryReachedPoint.recover.
