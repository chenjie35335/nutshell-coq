From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IBFCarryPCOwnerHistory IBFCarryRequestJointExecution LoadSynchronizedReceiptExecution EXMemoryReportExecutionAncestor EXMemoryReportExecutionAncestorFacts.
Module IBFCarrySameRunPrefix.






Definition supported choices initial whole(current:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(carry:NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.origin):Prop:=
 forall id source,carry=Some(id,source) ->
 exists capture prior_records distance,
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole capture prior_records /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices capture=id /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole distance capture current /\
 NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices capture)=source /\NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite source=true.
Lemma link_history choices initial whole before after carry:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)carry ->
 NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices after)
 (NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))carry).
Proof.
 move=>Link Old. destruct Link as[k older i0 s0 i1 s1 tok stores entry labels cache query output v0 v1 Actual Prefix Trace].
 cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]in Old|-*.
 exact(NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.step choices k older i0 s0 carry v0 Old).
Qed.
Lemma advance_supported choices initial whole before after records carry:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 supported choices initial whole before carry ->
 supported choices initial whole after(NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))carry).
Proof.
 move=>Execution Link Old id source At.
 unfold NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.advance in At. case Enabled:(NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))in At.
 - inversion At;subst id source. exists before,records,1.
   split;first exact Execution. split;first reflexivity.
   split;first exact(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole 0 before after after Link(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole after)).
   exact(conj Logic.eq_refl Enabled).
 - have[capture[prior_records[distance[Past[Cycle[Path[Same Overwrite]]]]]]]:=Old id source At.
   exists capture,prior_records,(Nat.add distance 1). split;first exact Past. split;first exact Cycle.
   split;last exact(conj Same Overwrite).
   apply(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.compose NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole distance 1 capture before after Path).
   exact(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole 0 before after after Link(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole after)).
Qed.
(* The saved carry may be overwritten with output invalid and is held across
   redirects. This replay records the exact earlier actual S point rather
   than choosing another history whose cycle happens to match. *)
Theorem actual_prefix choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists carry,NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)carry /\
 supported choices initial whole current carry.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists None. split;first exact(NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.initialized choices reset_inputs initial Init).
   move=>id source At;discriminate At.
 - have[carry[History Sources]]:=IH.
   exists(NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))carry).
   exact(conj(link_history _ _ _ _ _ _ Link History)(advance_supported _ _ _ _ _ _ _ Past Link Sources)).
Qed.
Theorem actual_waiting_source choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 (Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 2 \/
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 3) ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false] ->
 exists carry,NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)carry /\
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.value carry /\
 supported choices initial whole current carry.
Proof.
 move=>Execution State Mask. have[carry[History Sources]]:=actual_prefix choices initial whole current records Execution.
 exists carry. split;first exact History.
 exact(conj(IBFCarryRequestJointExecution.IBFCarryRequestJointExecution.waiting_value choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)carry(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History State Mask)Sources).
Qed.
Print Assumptions actual_waiting_source.
End IBFCarrySameRunPrefix.
