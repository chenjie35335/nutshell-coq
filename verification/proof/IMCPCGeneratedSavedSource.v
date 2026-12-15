From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCGeneratedCausalLedger.
Module IMCPCGeneratedSavedSource.








(* These are actual edges since the last write to the saved source. Captures
   may occur along this suffix; only cancellation and another write end it. *)
Inductive span choices initial whole:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->Prop:=
| here:forall current,span choices initial whole current current
| next:forall first before after records,
 span choices initial whole first before ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=false ->
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=false ->
 span choices initial whole first after.

Theorem actual_origin choices initial whole current ledger:
 IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole current ledger ->
 forall id store,IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger=Some(id,store) ->
 exists producer first records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole producer records /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices producer=id /\IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer=store /\
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel store=false /\IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite store=true /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer first /\
 span choices initial whole first current.
Proof.
 move=>History. induction History as[current records Run Zero|before after old records History IH Run Link Eval].
 - by move=>id store.
 - move=>id store Source. rewrite/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance in Source.
   case Clear:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))in Source;first discriminate Source.
   cbn[IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source]in Source.
   case Write:(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))in Source.
   + inversion Source;subst id store.
     exists before,after,records. repeat split;try assumption;try reflexivity.
     exact(here choices initial whole after).
   + have[producer[first[producer_records[Producer[Cycle[Store[Uncanceled[Written[Enter Path]]]]]]]]]:=IH id store Source.
     exists producer,first,producer_records.
     split;first exact Producer. split;first exact Cycle. split;first exact Store.
     split;first exact Uncanceled. split;first exact Written. split;first exact Enter.
     exact(next choices initial whole first before after records Path Run Link Clear Write).
Qed.
Print Assumptions actual_origin.
End IMCPCGeneratedSavedSource.
