From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXFunctionHistoryRaw PipelineResetCoherence PipelineFlushCoherence DUTIssueCaptureProgress EXTokenHistoryValidity.
Module EXIssueSurvivalWindow.
Definition present owner tokens:=
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner \/
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner \/
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner.
Lemma present_bound k last tokens owner :
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last tokens ->
 present owner tokens -> Nat.lt owner k.
Proof.
 intros [_ [EX [WB [Checker Rest]]]] [Slot|[Slot|Slot]];
 [rewrite Slot in EX;exact EX|rewrite Slot in WB;exact WB|rewrite Slot in Checker;exact Checker].
Qed.
Lemma past_present k store tokens owner :
 Store.acc(7922%num)store=Store.acc(1297%num)store -> owner<>k ->
 present owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens) ->
 present owner tokens /\ is_zero(Store.acc(1297%num)store)=true.
Proof.
 intros Reset Different [EX|[WB|Checker]].
 - unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in EX;cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token]in EX.
   destruct(is_zero(Store.acc(1297%num)store))eqn:R;last discriminate EX.
   split;last reflexivity. left.
   destruct(is_zero(Store.acc(8381%num)store));last discriminate EX.
   destruct(is_zero(Store.acc(8324%num)store));last(injection EX as Equal;exfalso;apply Different;symmetry;exact Equal).
   destruct(is_zero(Store.acc(8256%num)store));[exact EX|discriminate EX].
 - unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in WB;cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in WB.
   destruct(is_zero(Store.acc(1297%num)store))eqn:R;last discriminate WB.
   split;last reflexivity. left.
   destruct(is_zero(Store.acc(8320%num)store)),(is_zero(Store.acc(8256%num)store));cbn in WB;try discriminate WB;exact WB.
 - unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Checker;cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]in Checker.
   rewrite Reset in Checker. destruct(is_zero(Store.acc(1297%num)store))eqn:R;last discriminate Checker.
   split;last reflexivity. right;left;exact Checker.
Qed.
Lemma fresh_present k store tokens last :
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last tokens ->
 present k(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens) ->
 is_zero(Store.acc(1297%num)store)=true /\
 is_zero(Store.acc(8381%num)store)=true /\
 is_zero(Store.acc(8324%num)store)=false /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens)=Some k.
Proof.
 intros Order Present.
 have NoOld:~present k tokens by intro Old;have Bad:=present_bound k last tokens k Order Old;lia.
 destruct Present as[EX|[WB|Checker]].
 - have Saved:=EX. unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in EX;cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token]in EX.
   destruct(is_zero(Store.acc(1297%num)store))eqn:R;last discriminate EX.
   destruct(is_zero(Store.acc(8381%num)store))eqn:F;last discriminate EX.
   destruct(is_zero(Store.acc(8324%num)store))eqn:I.
   + destruct(is_zero(Store.acc(8256%num)store));last discriminate EX. exfalso;apply NoOld;left;exact EX.
   + repeat split;assumption.
 - unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in WB;cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in WB.
   destruct(is_zero(Store.acc(1297%num)store)&&is_zero(Store.acc(8320%num)store)&& ~~is_zero(Store.acc(8256%num)store));last discriminate WB.
   exfalso;apply NoOld;left;exact WB.
 - unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Checker;cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]in Checker.
   destruct(is_zero(Store.acc(7922%num)store));last discriminate Checker.
   exfalso;apply NoOld;right;left;exact Checker.
Qed.
Definition creation choices owner (final_stores:nat->option Store.t) : Prop :=
 exists older inputs0 states0 inputs1 states1 tokens stores
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs0 states0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner.+1)states0 inputs1 states1),
 EXFunctionHistory.EXFunctionHistory.origin_history choices owner states0 tokens stores /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices owner.+1 states1
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue owner(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores) /\
 is_zero(Store.acc(1297%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true /\
 is_zero(Store.acc(8381%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true /\
 is_zero(Store.acc(8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)=Some owner /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)=EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens /\
 final_stores owner=Some(ActualRegisterLane.ActualRegisterLane.lane_store v0).
Lemma creation_ext choices owner stores new_stores : new_stores owner=stores owner ->
 creation choices owner stores -> creation choices owner new_stores.
Proof. intro Same. unfold creation. by rewrite Same. Qed.
Theorem surviving_creation choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) :
 forall owner,present owner tokens -> creation choices owner stores.
Proof.
 induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 t origin v0 v1 History IH Evaluate].
 - intros owner [EX|[WB|Checker]];discriminate.
 - intros owner Present.
   have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 t (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 t origin History).
   have [_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ v0.
   destruct(Nat.eq_dec owner k)as[Same|Different].
   + subst owner. have [R[F[I EX]]]:=fresh_present k _ t last Order Present.
     exists older,i0,s0,i1,s1,t,origin,v0,v1.
     split;first exact History. split.
     * exact(EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 t origin v0 v1 History Evaluate).
     * split;first exact R. split;first exact F. split;first exact I. split;first exact EX.
       split.
       -- cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]. rewrite Reset R. reflexivity.
       -- split;last exact(EXFunctionHistory.EXFunctionHistory.record_issue_new k _ origin I).
          have [_ Flush]:=PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal choices _ _ _ _ v0.
          have [Valid _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k s0 t (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 t origin History) _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
          case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token t)=>[old_owner|].
          ++ have Live:is_zero(Store.acc(8009%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false.
             { rewrite Slot in Valid. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied EXWBCheckerTokenStep.EXWBCheckerTokenStep.active]in Valid.
               change (true = ~~ is_zero(Store.acc(8009%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))) in Valid.
               destruct(is_zero(Store.acc(8009%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0)))eqn:Live;[discriminate Valid|reflexivity]. }
             have Advance:=DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb choices _ _ _ _ v0 I Live.
             cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite R -Flush F Advance Slot. reflexivity.
          ++ cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite Slot. destruct(is_zero(Store.acc(1297%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))&&is_zero(Store.acc(8320%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))&& ~~is_zero(Store.acc(8256%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0)));reflexivity.
   + have [Past _]:=past_present k _ t owner Reset Different Present.
     apply(creation_ext choices owner origin _);last exact(IH owner Past).
     unfold EXFunctionHistory.EXFunctionHistory.record_issue.
     destruct(is_zero(Store.acc(8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0)));first reflexivity.
     have NotEqual:Nat.eqb owner k=false by apply Nat.eqb_neq.
     by rewrite NotEqual.
Qed.
Theorem checker_surviving_creation choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner -> creation choices owner stores.
Proof. intro Slot. apply(surviving_creation choices k states tokens stores History owner). right;right;exact Slot. Qed.
Print Assumptions checker_surviving_creation.
End EXIssueSurvivalWindow.
