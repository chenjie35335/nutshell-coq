From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CacheFakePendingFlagStep CacheFakeActualStateWidth CacheFakeActualNeedWidth CacheFakeActualAlreadyWidth.
Module CacheFakePendingFlagCauses.
Module Control:=CacheFakePendingFlagControl.CacheFakePendingFlagControl.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Lemma state_word_cases word:size word= 3 ->exists s,word=Control.word s.
Proof.
 move=>Width. destruct word as[|b0[|b1[|b2[|b3 rest]]]];cbn in Width;try discriminate.
 destruct b0,b1,b2;first[exists Control.Idle;reflexivity|exists Control.MemReq;reflexivity|exists Control.MemResp;reflexivity|exists Control.MMIOReq;reflexivity|exists Control.MMIOResp;reflexivity|exists Control.WaitResp;reflexivity|exists Control.Invalid6;reflexivity|exists Control.Invalid7;reflexivity].
Qed.
Lemma frontier_word {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)s already need flush high valid ready id typ word:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(A.lane_store view)(Control.frontier s already need flush high valid ready) ->
 List.In(id,(typ,word))(Control.frontier s already need flush high valid ready) ->Store.acc id(A.lane_store view)=word.
Proof. move=>Facts Member. exact(proj2((proj1(List.Forall_forall _ _)Facts)_ Member)). Qed.
Theorem actual_step choices initial whole current records:
 S.execution choices initial whole current records ->
 exists s already need flush high valid ready,
 Store.acc 5591%num(A.lane_store(E.actual choices current))=Control.word s /\
 Store.acc 5585%num(A.lane_store(E.actual choices current))=[::already] /\
 Store.acc 5587%num(A.lane_store(E.actual choices current))=[::need] /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types(E.actual choices current))(A.lane_store(E.actual choices current))(Control.frontier s already need flush high valid ready) /\
 Store.acc 5587%num(C.next_registers(V.view_state(E.actual choices current)))=[::if ~~is_zero(Store.acc 157%num(A.lane_store(E.actual choices current)))then false else Control.next_need s need flush] /\
 Store.acc 5585%num(C.next_registers(V.view_state(E.actual choices current)))=[::if ~~is_zero(Store.acc 157%num(A.lane_store(E.actual choices current)))then false else Control.next_already s already valid ready].
Proof.
 move=>Run.
 have[s State]:=state_word_cases _ (CacheFakeActualStateWidth.CacheFakeActualStateWidth.actual_width choices initial whole current records Run).
 have[already Already]:=CacheFakeActualAlreadyWidth.CacheFakeActualAlreadyWidth.actual_bits choices initial whole current records Run.
 have[need Need]:=CacheFakeActualNeedWidth.CacheFakeActualNeedWidth.actual_bits choices initial whole current records Run.
 have[flush[high[valid[ready[Facts[NextNeed NextAlready]]]]]]:=CacheFakePendingFlagStep.CacheFakePendingFlagStep.actual_next(E.actual choices current)s already need State Already Need.
 exists s,already,need,flush,high,valid,ready. exact(conj State(conj Already(conj Need(conj Facts(conj NextNeed NextAlready))))).
Qed.
Theorem actual_idle_clear choices initial whole current records:
 S.execution choices initial whole current records ->
 Store.acc 5591%num(A.lane_store(E.actual choices current))=zeros 3 ->
 Store.acc 5587%num(C.next_registers(V.view_state(E.actual choices current)))=zeros 1 /\
 Store.acc 5585%num(C.next_registers(V.view_state(E.actual choices current)))=zeros 1.
Proof.
 move=>Run Idle.
 have[s[already[need[flush[high[valid[ready[State[Already[Need[Facts[NextNeed NextAlready]]]]]]]]]]]]:=actual_step choices initial whole current records Run.
 rewrite Idle in State. destruct s;try discriminate State.
 rewrite NextNeed NextAlready. by destruct(is_zero(Store.acc 157%num(A.lane_store(E.actual choices current)))).
Qed.
Theorem actual_need_cause choices initial whole current records:
 S.execution choices initial whole current records ->
 is_zero(Store.acc 5587%num(C.next_registers(V.view_state(E.actual choices current))))=false ->
 is_zero(Store.acc 5587%num(A.lane_store(E.actual choices current)))=false \/
 is_zero(extract 0 0(Store.acc 140%num(A.lane_store(E.actual choices current))))=false.
Proof.
 move=>Run Hot.
 have[s[already[need[flush[high[valid[ready[State[Already[Need[Facts[NextNeed NextAlready]]]]]]]]]]]]:=actual_step choices initial whole current records Run.
 have Flush:=frontier_word(E.actual choices current)s already need flush high valid ready 140%num(Fuint 2)[::flush;high]Facts ltac:(cbn[Control.frontier List.In];tauto).
 rewrite Need Flush. destruct need,flush;cbn;try(left;reflexivity);try(right;reflexivity).
 have Zero:Store.acc 5587%num(C.next_registers(V.view_state(E.actual choices current)))=[::false].
 { rewrite NextNeed /Control.next_need. destruct s;destruct(is_zero(Store.acc 157%num(A.lane_store(E.actual choices current))));reflexivity. }
 rewrite Zero in Hot. discriminate Hot.
Qed.
Theorem actual_already_cause choices initial whole current records:
 S.execution choices initial whole current records ->
 is_zero(Store.acc 5585%num(C.next_registers(V.view_state(E.actual choices current))))=false ->
 is_zero(Store.acc 5585%num(A.lane_store(E.actual choices current)))=false \/
 (is_zero(Store.acc 142%num(A.lane_store(E.actual choices current)))=false /\
 is_zero(Store.acc 185%num(A.lane_store(E.actual choices current)))=false).
Proof.
 move=>Run Hot.
 have[s[already[need[flush[high[valid[ready[State[Already[Need[Facts[NextNeed NextAlready]]]]]]]]]]]]:=actual_step choices initial whole current records Run.
 have Ready:=frontier_word(E.actual choices current)s already need flush high valid ready 142%num(Fuint 1)[::ready]Facts ltac:(cbn[Control.frontier List.In];tauto).
 have Valid:=frontier_word(E.actual choices current)s already need flush high valid ready 185%num(Fuint 1)[::valid]Facts ltac:(cbn[Control.frontier List.In];tauto).
 rewrite Already Ready Valid. destruct already,ready,valid;cbn;try(left;reflexivity);try(right;split;reflexivity).
 all:have Zero:Store.acc 5585%num(C.next_registers(V.view_state(E.actual choices current)))=[::false].
 all:try(solve[rewrite NextAlready /Control.next_already;destruct s;destruct(is_zero(Store.acc 157%num(A.lane_store(E.actual choices current))));reflexivity]).
 all:rewrite Zero in Hot;discriminate Hot.
Qed.
Print Assumptions actual_need_cause.
Print Assumptions actual_already_cause.
Print Assumptions actual_idle_clear.
End CacheFakePendingFlagCauses.
