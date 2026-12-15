From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import ActualRegisterLane.
From NutProof Require LoadDepartedBirthTimestamp.
Module LoadDepartedBirthConsume.





Definition store {choices}(point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).

Lemma wb_owner_fields k values tokens owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k values tokens)=Some owner ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner /\is_zero(Store.acc 1297%num values)=true /\
 is_zero(Store.acc 8320%num values)=true /\is_zero(Store.acc 8256%num values)=false.
Proof.
 move=>WB. unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in WB. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in WB.
 case Reset:(is_zero(Store.acc 1297%num values))in WB;
 case Flush:(is_zero(Store.acc 8320%num values))in WB;
 case Consumed:(is_zero(Store.acc 8256%num values))in WB;
 cbn[andb negb]in WB;try discriminate WB.
 exact(conj WB(conj Reset(conj Flush Consumed))).
Qed.

Lemma consumed_next_ex_cases k values tokens:
 is_zero(Store.acc 1297%num values)=true ->is_zero(Store.acc 8256%num values)=false ->
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k values tokens)=None /\
  (is_zero(Store.acc 8381%num values)=false \/is_zero(Store.acc 8324%num values)=true)) \/
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k values tokens)=Some k /\
  is_zero(Store.acc 8381%num values)=true /\is_zero(Store.acc 8324%num values)=false).
Proof.
 move=>Reset Consumed. unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token]. rewrite Reset Consumed.
 case Flush:(is_zero(Store.acc 8381%num values)).
 - case Issue:(is_zero(Store.acc 8324%num values)).
   + left. split;first reflexivity. right;reflexivity.
   + right. repeat split;reflexivity.
 - left. split;first reflexivity. left;reflexivity.
Qed.

Definition next_ex_cause {choices}(before response:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)=None /\
  (is_zero(Store.acc 8381%num(store before))=false \/is_zero(Store.acc 8324%num(store before))=true)) \/
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before) /\
  is_zero(Store.acc 8381%num(store before))=true /\is_zero(Store.acc 8324%num(store before))=false).

Lemma link_owner_consumed q choices initial whole before response owner:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole before response ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)=Some owner ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner /\
 is_zero(Store.acc 1297%num(store before))=true /\is_zero(Store.acc 8320%num(store before))=true /\
 is_zero(Store.acc 8256%num(store before))=false /\next_ex_cause before response.
Proof.
 move=>Link WB.
 destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Execution Prefix History].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens]in WB.
 have[EX[Reset[Flush Consumed]]]:=wb_owner_fields k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tok owner WB.
 have Cases:=consumed_next_ex_cases k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tok Reset Consumed.
 exact(conj EX(conj Reset(conj Flush(conj Consumed Cases)))).
Qed.

(* The departed response is the current WB point itself. Its incoming edge
   actually consumed the retained owner, with reset and WB flush clear.
   EX is now empty through consume/EX flush, or holds that edge's new issue.
   No claim of reachability or ISA violation is made here. *)
Theorem departed_birth_actual_timing q choices initial whole before response current steps captured owner:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole before response ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole steps response current ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)<>Some owner ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 steps=0 /\response=current /\EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current=(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).+1 /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner /\
 is_zero(Store.acc 1297%num(store before))=true /\is_zero(Store.acc 8320%num(store before))=true /\
 is_zero(Store.acc 8256%num(store before))=false /\next_ex_cause before response.
Proof.
 move=>Link Entry Token Path Departed WB.
 have[Zero Same]:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.departed_birth_is_current
  q choices initial whole before response current steps captured owner Link Entry Token Path Departed WB.
 have ResponseWB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)=Some owner.
 { rewrite Same. exact WB. }
 have Fields:=link_owner_consumed q choices initial whole before response owner Link ResponseWB.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle q choices initial whole before response Link.
 split;first exact Zero. split;first exact Same. split.
 - rewrite -Same. exact Cycle.
 - exact Fields.
Qed.
Print Assumptions departed_birth_actual_timing.
End LoadDepartedBirthConsume.
