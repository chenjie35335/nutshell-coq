From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring CheckerRoutes
 FrontendPCTransport DUTIssuePCContract WBUPCContract CommitPCContract
 PCPortRegisters PCPortCursor PCPortReference PCPortQueue.
Module PCPortHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Module B:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp S.table.
(* The high 25 bits must be the sign padding of the 39-bit frontend address. *)
Definition canonical pc := size pc = 64 /\
 high 25 pc = if ~~ is_zero (CommitPCContract.CommitPCContract.pc_sign_bit (C.fit (Fuint 39) pc)) then nseq 25 true else nseq 25 false.
Lemma signed pc : canonical pc -> CommitPCContract.CommitPCContract.pc_sign_extension39 (C.fit (Fuint 39) pc) = pc.
Proof.
 move=> [Len High]. unfold CommitPCContract.CommitPCContract.pc_sign_extension39. rewrite -High.
 rewrite (B.fit_at_width 25 _ (size_high 25 pc)) B.fit_uint_low B.fit_uint_low.
 have Split : low 39 pc ++ high 25 pc = pc by apply cat_low_high;exact (Logic.eq_sym Len).
 by rewrite Split -Len low_size.
Qed.
Section Stages.
Variables (f:PCPortQueue.PCPortQueue.slot) (t j i w:nat) (pc:nat->bits).
Hypotheses (TJ:t<j) (JI:j<i) (IW:i<w).
Local Notation word := (pc w.+2).
Local Notation narrow := (C.fit (Fuint 39) word).
(* t selects the frontend instruction. j inserts it into dispatch slot f.
   i consumes the selected slot. w enables the execute-to-WB capture.
   Bubbles are permitted throughout. *)
Definition packet k s :=
 (k = t -> is_zero (Store.acc 82683%num s) = false /\
           C.fit (Fuint 39) (Store.acc 86767%num s) = narrow) /\
 (t<k -> k<j -> is_zero (Store.acc 82683%num s) = true) /\
 (k = j -> PCPortQueue.PCPortQueue.push f s) /\ (j<k -> k<i -> PCPortQueue.PCPortQueue.hold s) /\
 (k = i -> Store.acc 312%num s = PCPortQueue.PCPortQueue.index f /\ is_zero (Store.acc 8924%num s) = false) /\
 (i<k -> k<w -> is_zero (Store.acc 8924%num s) = true) /\
 (k = w -> is_zero (Store.acc 8856%num s) = false).
Definition stages k s :=
 (t<k -> k<=j -> Store.acc 81525%num s = narrow) /\
 (j<k -> k<=i -> Store.acc (PCPortQueue.PCPortQueue.reg f) s = narrow) /\
 (i<k -> k<=w -> Store.acc 7676%num s = narrow) /\
 (k = w.+1 -> Store.acc 7564%num s = narrow) /\
 (k = w.+2 -> Store.acc 8988%num s = CommitPCContract.CommitPCContract.pc_sign_extension39 narrow).
Lemma advance {choices k prev samp states next other}
 (v:edge_view choices (F.Cycle k) prev samp states)
 (u:edge_view choices (F.Cycle k.+1) states next other) :
 packet k (lane_store v) -> stages k (lane_store v) -> stages k.+1 (lane_store u).
Proof.
 move=> [Fetch [Wait [Enq [Stay [Issue [Busy WB]]]]]] [Dec [Slot [Ex [Back _]]]].
 split.
 - move=> After Before. rewrite (FrontendPCTransport.FrontendPCTransport.actual_two_views _ _ _ _ _ _ _ _ v u).
   have /orP [Eq|Lt] : (t==k)||(t<k) by rewrite -leq_eqVlt.
   + have [Capture Where] := Fetch (Logic.eq_sym (eqP Eq)).
     by rewrite Capture (FrontendPCTransport.FrontendPCTransport.ibf_output_pc v) Where B.fit_idempotent.
   + by rewrite (Wait Lt Before) (Dec Lt (ltnW Before)) B.fit_idempotent.
 split.
 - move=> After Before. unfold PCPortQueue.PCPortQueue.reg.
   rewrite (PCPortRegisters.PCPortRegisters.carry u (PCPortQueue.PCPortQueue.bank f) _ (view_root v)). fold (PCPortQueue.PCPortQueue.reg f).
   have /orP [Eq|Lt] : (j==k)||(j<k) by rewrite -leq_eqVlt.
   + have E:=Logic.eq_sym (eqP Eq). subst k.
     rewrite (PCPortQueue.PCPortQueue.capture v f (Enq Logic.eq_refl)) (FrontendPCTransport.FrontendPCTransport.decoder_input_pc v) (Dec TJ (leqnn j)).
     by rewrite !B.fit_idempotent.
   + by rewrite (PCPortQueue.PCPortQueue.retain v f (Stay Lt Before)) (Slot Lt (ltnW Before)) B.fit_idempotent.
 split.
 - move=> After Before. have /orP [Eq|Lt] : (i==k)||(i<k) by rewrite -leq_eqVlt.
   + have E:=Logic.eq_sym (eqP Eq). subst k. have [Tail Active]:=Issue Logic.eq_refl.
     rewrite (DUTIssuePCContract.DUTIssuePCContract.issue_pc_two_views _ _ _ _ _ _ _ _ v u Active).
     have Y:=Slot JI (leqnn i). unfold lane_store in Y.
     by rewrite /lane_store (PCPortQueue.PCPortQueue.issue (PCPortRegisters.PCPortRegisters.snap v) f Tail) Y !B.fit_idempotent.
   + by rewrite (DUTIssuePCContract.DUTIssuePCContract.issue_pc_hold_two_views _ _ _ _ _ _ _ _ v u (Busy Lt Before))
      (Ex Lt (ltnW Before)) B.fit_idempotent.
 split.
 - move=> E. have Z:=Nat.succ_inj _ _ E. subst k.
   rewrite (WBUPCContract.WBUPCContract.wbu_pc_two_views _ _ _ _ _ _ _ _ v u (WB Logic.eq_refl)).
   have Y:=Ex IW (leqnn w). unfold lane_store in Y.
   by rewrite /lane_store (path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ PCPortQueue.PCPortQueue.execute) Y !B.fit_idempotent.
 - move=> E. have Y:=Back (Nat.succ_inj _ _ E). unfold lane_store in Y.
   by rewrite (CommitPCContract.CommitPCContract.commit_pc_two_views _ _ _ _ _ _ _ _ v u) /lane_store
     (path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ PCPortQueue.PCPortQueue.wb) Y B.fit_idempotent.
Qed.
Definition scope phase states := match phase with
 | F.Initial => True
 | F.Cycle k => forall state, C.state_at [::] states = Some state ->
    packet k (C.current_values state) /\ PCPortCursor.PCPortCursor.follows pc k (C.current_values state)
 end.
Definition inv choices n states := match n with
 | 0 => True
 | k.+1 => exists prev sample (v:edge_view choices (F.Cycle k) prev sample states),
   packet k (lane_store v) /\ stages k (lane_store v) /\
   (0<k -> Store.acc 11601%num (lane_store v) = pc k) /\
   Store.acc 11601%num (C.next_registers (view_state v)) = pc k.+1
 end.
Lemma run choices inputs result :
 generated_lo_run choices inputs = Some result ->
 P.assumptions_along generated_lo_circuit choices inputs scope ->
 inv choices (R.input_count inputs) (C.final_state result).
Proof.
 move=> Run Along. refine (PCPortCursor.PCPortCursor.run choices inputs result scope (inv choices) _ _ Run Along).
 - by move=> sample states Init.
 - move=> k prev sample states Bound Prior Lookup Eval Legal.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have [This Next]:=Legal _ (view_root v).
   exists prev,sample,v. split;first exact This.
   have Link : 0<k -> Store.acc 11601%num (lane_store v) = pc k.
   { destruct k;first done. move=> _.
     have [older [old [before [_ [_ [_ Saved]]]]]]:=Prior.
     rewrite (PCPortRegisters.PCPortRegisters.carry v PCPortRegisters.PCPortRegisters.Arch _ (view_root before)). exact Saved. }
   split.
   + destruct k.
     * unfold stages. rewrite !ltn0. repeat split; by move=> //.
     * have [older [old [before [Packet [Stages _]]]]]:=Prior.
       exact (advance before v Packet Stages).
   + split;first exact Link. exact (PCPortCursor.PCPortCursor.transition v pc Lookup Eval Next Link).
Qed.
Theorem compare choices inputs result :
 generated_lo_run choices inputs = Some result ->
 R.input_count inputs = w.+3 -> canonical word ->
 P.assumptions_along generated_lo_circuit choices inputs scope ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Count Canon Along.
 have Hist:=run choices inputs result Run Along. rewrite Count in Hist.
 have [prev [sample [v [_ [[_ [_ [_ [_ FinalPC]]]] [Now _]]]]]]:=Hist.
 have Mem : List.In route_PC_now routes. { do 71 right;by left. }
 have [state [te Snap]]:=S.observed choices inputs result Run.
 have Root:=view_root v. rewrite (S.root Snap) in Root.
 apply (from_sources Snap route_PC_now Mem).
 move=> _. change (C.fit (Fuint 64) (Store.acc 8988%num (C.current_values state)) =
   C.fit (Fuint 64) (Store.acc 11601%num (C.current_values state))).
 rewrite (Some_inj Root). change (C.fit (Fuint 64) (Store.acc 8988%num (lane_store v)) =
   C.fit (Fuint 64) (Store.acc 11601%num (lane_store v))).
 by rewrite (FinalPC Logic.eq_refl) (Now (ltn0Sn _)) (signed _ Canon).
Qed.
End Stages.
Definition supported choices inputs :=
 exists f t j i w (pc:nat->bits), t<j /\ j<i /\ i<w /\ R.input_count inputs = w.+3 /\ canonical (pc w.+2) /\
 P.assumptions_along generated_lo_circuit choices inputs (scope f t j i w pc).
Theorem assertion77 choices inputs result :
 generated_lo_run choices inputs = Some result -> supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run [f [t [j [i [w [pc [a [b [c [len [canon track]]]]]]]]]]].
 exact (compare f t j i w pc a b c choices inputs result Run len canon track).
Qed.
Print Assumptions assertion77.
End PCPortHistory.
