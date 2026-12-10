From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCGeneratedCausalLedger.
Module IMPCGeneratedSavedSource.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Saved:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.

(* These are actual edges since the last write to the saved source. Captures
   may occur along this suffix; only cancellation and another write end it. *)
Inductive span choices initial whole:P.point choices->P.point choices->Prop:=
| here:forall current,span choices initial whole current current
| next:forall first before after records,
 span choices initial whole first before ->S.execution choices initial whole before records ->
 P.link Q.LoadQueue choices initial whole before after ->
 Cancel.cancel(Debt.point_store choices before)=false ->
 Saved.overwrite(Debt.point_store choices before)=false ->
 span choices initial whole first after.

Theorem actual_origin choices initial whole current ledger:
 Gen.history choices initial whole current ledger ->
 forall id store,Gen.saved_source ledger=Some(id,store) ->
 exists producer first records,
 S.execution choices initial whole producer records /\
 P.cycle choices producer=id /\Debt.point_store choices producer=store /\
 Cancel.cancel store=false /\Saved.overwrite store=true /\
 P.link Q.LoadQueue choices initial whole producer first /\
 span choices initial whole first current.
Proof.
 move=>History. induction History as[current records Run Zero|before after old records History IH Run Link Eval].
 - by move=>id store.
 - move=>id store Source. rewrite/Gen.advance in Source.
   case Clear:(Cancel.cancel(Debt.point_store choices before))in Source;first discriminate Source.
   cbn[Gen.saved_source]in Source.
   case Write:(Saved.overwrite(Debt.point_store choices before))in Source.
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
End IMPCGeneratedSavedSource.
