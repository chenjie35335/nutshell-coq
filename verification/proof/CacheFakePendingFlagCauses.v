From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CacheFakePendingFlagStep CacheFakeActualStateWidth CacheFakeActualNeedWidth CacheFakeActualAlreadyWidth.
Module CacheFakePendingFlagCauses.






Lemma state_word_cases word:size word= 3 ->exists s,word=NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.word s.
Proof.
 move=>Width. destruct word as[|b0[|b1[|b2[|b3 rest]]]];cbn in Width;try discriminate.
 destruct b0,b1,b2;first[exists NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.Idle;reflexivity|exists NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.MemReq;reflexivity|exists NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.MemResp;reflexivity|exists NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.MMIOReq;reflexivity|exists NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.MMIOResp;reflexivity|exists NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.WaitResp;reflexivity|exists NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.Invalid6;reflexivity|exists NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.Invalid7;reflexivity].
Qed.
Lemma frontier_word {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)s already need flush high valid ready id typ word:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.frontier s already need flush high valid ready) ->
 List.In(id,(typ,word))(NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.frontier s already need flush high valid ready) ->Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=word.
Proof. move=>Facts Member. exact(proj2((proj1(List.Forall_forall _ _)Facts)_ Member)). Qed.
Theorem actual_step choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists s already need flush high valid ready,
 Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.word s /\
 Store.acc 5585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::already] /\
 Store.acc 5587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::need] /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.frontier s already need flush high valid ready) /\
 Store.acc 5587%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=[::if ~~is_zero(Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))then false else NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_need s need flush] /\
 Store.acc 5585%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=[::if ~~is_zero(Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))then false else NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_already s already valid ready].
Proof.
 move=>Run.
 have[s State]:=state_word_cases _ (CacheFakeActualStateWidth.CacheFakeActualStateWidth.actual_width choices initial whole current records Run).
 have[already Already]:=CacheFakeActualAlreadyWidth.CacheFakeActualAlreadyWidth.actual_bits choices initial whole current records Run.
 have[need Need]:=CacheFakeActualNeedWidth.CacheFakeActualNeedWidth.actual_bits choices initial whole current records Run.
 have[flush[high[valid[ready[Facts[NextNeed NextAlready]]]]]]:=CacheFakePendingFlagStep.CacheFakePendingFlagStep.actual_next(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)s already need State Already Need.
 exists s,already,need,flush,high,valid,ready. exact(conj State(conj Already(conj Need(conj Facts(conj NextNeed NextAlready))))).
Qed.
Theorem actual_idle_clear choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 3 ->
 Store.acc 5587%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=zeros 1 /\
 Store.acc 5585%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=zeros 1.
Proof.
 move=>Run Idle.
 have[s[already[need[flush[high[valid[ready[State[Already[Need[Facts[NextNeed NextAlready]]]]]]]]]]]]:=actual_step choices initial whole current records Run.
 rewrite Idle in State. destruct s;try discriminate State.
 rewrite NextNeed NextAlready. by destruct(is_zero(Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
Qed.
Theorem actual_need_cause choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 5587%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))=false ->
 is_zero(Store.acc 5587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false \/
 is_zero(extract 0 0(Store.acc 140%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))=false.
Proof.
 move=>Run Hot.
 have[s[already[need[flush[high[valid[ready[State[Already[Need[Facts[NextNeed NextAlready]]]]]]]]]]]]:=actual_step choices initial whole current records Run.
 have Flush:=frontier_word(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)s already need flush high valid ready 140%num(Fuint 2)[::flush;high]Facts ltac:(cbn[NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.frontier List.In];tauto).
 rewrite Need Flush. destruct need,flush;cbn;try(left;reflexivity);try(right;reflexivity).
 have Zero:Store.acc 5587%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=[::false].
 { rewrite NextNeed /NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_need. destruct s;destruct(is_zero(Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))));reflexivity. }
 rewrite Zero in Hot. discriminate Hot.
Qed.
Theorem actual_already_cause choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 5585%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))=false ->
 is_zero(Store.acc 5585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false \/
 (is_zero(Store.acc 142%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false /\
 is_zero(Store.acc 185%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false).
Proof.
 move=>Run Hot.
 have[s[already[need[flush[high[valid[ready[State[Already[Need[Facts[NextNeed NextAlready]]]]]]]]]]]]:=actual_step choices initial whole current records Run.
 have Ready:=frontier_word(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)s already need flush high valid ready 142%num(Fuint 1)[::ready]Facts ltac:(cbn[NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.frontier List.In];tauto).
 have Valid:=frontier_word(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)s already need flush high valid ready 185%num(Fuint 1)[::valid]Facts ltac:(cbn[NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.frontier List.In];tauto).
 rewrite Already Ready Valid. destruct already,ready,valid;cbn;try(left;reflexivity);try(right;split;reflexivity).
 all:have Zero:Store.acc 5585%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=[::false].
 all:try(solve[rewrite NextAlready /NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_already;destruct s;destruct(is_zero(Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))));reflexivity]).
 all:rewrite Zero in Hot;discriminate Hot.
Qed.
Print Assumptions actual_need_cause.
Print Assumptions actual_already_cause.
Print Assumptions actual_idle_clear.
End CacheFakePendingFlagCauses.
