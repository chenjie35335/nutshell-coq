From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualRegisterLane.
From NutProof Require EXWBCheckerTokenStep EXWBCheckerTokenOrder EXWBCheckerOrderedHistory EXFunctionHistoryRaw EXMemoryReportExecutionAncestor.
Module LoadWBResponseTimestamp.



Definition above id(slot:option nat):Prop:=match slot with None=>True|Some current=>Nat.lt id current end.
Lemma advance_above id k store tokens:
 Nat.lt id k ->above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens) ->
 above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens)) /\above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens)).
Proof.
 move=>Bound EX. unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. split.
 - case:(is_zero(Store.acc 1297%num store));last exact Logic.I.
   case:(is_zero(Store.acc 8381%num store));last exact Logic.I.
   case:(is_zero(Store.acc 8324%num store));last exact Bound.
   case:(is_zero(Store.acc 8256%num store));[exact EX|exact Logic.I].
 - case:(is_zero(Store.acc 1297%num store)&&is_zero(Store.acc 8320%num store)&&~~is_zero(Store.acc 8256%num store));[exact EX|exact Logic.I].
Qed.
Lemma after_wb_above id k store last tokens:
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last tokens ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some id ->
 Nat.lt id k /\above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens)) /\above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens)).
Proof.
 move=>Order WB.
 destruct Order as[LastBound[EXBound[WBBound[CheckerBound[LastEX[LastWB[LastChecker[CheckerWB[CheckerEX WBEX]]]]]]]]].
 unfold EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in WBBound. rewrite WB in WBBound.
 unfold EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes in WBEX. rewrite WB in WBEX.
 exact(conj WBBound(advance_above id k store tokens WBBound WBEX)).
Qed.
Lemma link_above q choices initial whole first next id:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole first next ->
 Nat.lt id(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first) ->above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)) ->
 Nat.lt id(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices next) /\above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)) /\above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)).
Proof.
 move=>Link Bound EX. destruct Link.
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]in Bound,EX|-*.
 split;first lia. exact(advance_above _ _ _ _ Bound EX).
Qed.
Lemma link_after_wb q choices initial whole first next id remembered:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole first next ->
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first)remembered(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)=Some id ->
 Nat.lt id(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices next) /\above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)) /\above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)).
Proof.
 move=>Link Order WB.
 destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Execution Prefix History].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]in Order,WB|-*.
 have[Bound[EX NextWB]]:=after_wb_above id k(ActualRegisterLane.ActualRegisterLane.lane_store v0)remembered tok Order WB.
 split;first lia. exact(conj EX NextWB).
Qed.
Lemma ancestor_above q choices initial whole n first last id:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n first last ->
 Nat.lt id(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first) ->above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)) ->above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)) ->
 above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last)) /\above id(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last)).
Proof.
 move=>Path. induction Path as[first|n first middle last Link Path IH].
 - move=>Bound EX WB. exact(conj EX WB).
 - move=>Bound EX WB. have[NextBound[NextEX NextWB]]:=link_above _ _ _ _ _ _ _ Link Bound EX.
   exact(IH NextBound NextEX NextWB).
Qed.
Theorem positive_ancestor_wb_distinct q choices initial whole n first last id:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n.+1 first last ->
 EXFunctionHistory.EXFunctionHistory.origin_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices first)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices first) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last)<>Some id.
Proof.
 move=>Path History WB. inversion Path as[|steps start middle finish Link Tail];subst.
 have[remembered Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have[NextBound[EX WBNext]]:=link_after_wb _ _ _ _ _ _ _ _ Link Order WB.
 have[_ End]:=ancestor_above _ _ _ _ _ _ _ _ Tail NextBound EX WBNext.
 move=>Same. unfold above in End. rewrite Same in End. lia.
Qed.
(* The same actual owner cannot be the WB slot at two different points on
   one real memory ancestor chain. Reset/flush/store values remain arbitrary. *)
Theorem same_wb_point q choices initial whole n first last id:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n first last ->
 EXFunctionHistory.EXFunctionHistory.origin_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices first)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices first) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last)=Some id ->
 n=0 /\first=last.
Proof.
 move=>Path History First Last.
 have Zero:n=0.
 { destruct n as[|n];first reflexivity.
   exfalso. exact(positive_ancestor_wb_distinct q choices initial whole n first last id Path History First Last). }
 split;first exact Zero. subst n. inversion Path;subst;reflexivity.
Qed.
Print Assumptions same_wb_point.
End LoadWBResponseTimestamp.
