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
From NutFixed Require Import PCPortHistory EventPortDelay.
Module EventPortOrigin.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp S.table.
(* Derive the event PC at EX before the WB data register. A held WB
   register therefore requires no premise about its contents. *)
Section Stages.
Variables (f:PCPortQueue.PCPortQueue.slot) (t j i w:nat) (pc:nat->bits).
Hypotheses (TJ:t<j) (JI:j<i) (IW:i<w).
Local Notation word := (pc w.+2).
Local Notation narrow := (C.fit (Fuint 39) word).
(* t selects the frontend instruction. j inserts it into dispatch slot f.
   i consumes the selected slot. w identifies the EX sample for this event.
   Bubbles are permitted throughout. *)
Definition packet k s :=
 (k = t -> is_zero (Store.acc 82683%num s) = false /\
           C.fit (Fuint 39) (Store.acc 86767%num s) = narrow) /\
 (t<k -> k<j -> is_zero (Store.acc 82683%num s) = true) /\
 (k = j -> PCPortQueue.PCPortQueue.push f s) /\ (j<k -> k<i -> PCPortQueue.PCPortQueue.hold s) /\
 (k = i -> Store.acc 312%num s = PCPortQueue.PCPortQueue.index f /\ is_zero (Store.acc 8924%num s) = false) /\
 (i<k -> k<w -> is_zero (Store.acc 8924%num s) = true).
Definition scope phase states := match phase with
 | F.Initial => True
 | F.Cycle k => forall state, C.state_at [::] states=Some state ->
    packet k (C.current_values state) /\ PCPortCursor.PCPortCursor.follows pc k (C.current_values state)
 end.
Fixpoint inv choices n states := match n with
 | 0 => True
 | k.+1 => exists prev sample (v:edge_view choices (F.Cycle k) prev sample states),
   packet k (lane_store v) /\
   (k<=w -> PCPortHistory.PCPortHistory.stages f t j i w pc k (lane_store v)) /\
   (0<k -> Store.acc 11601%num (lane_store v)=pc k) /\
   Store.acc 11601%num (C.next_registers (view_state v))=pc k.+1 /\
   inv choices k prev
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
     have [older [old [before [_ [_ [_ [Saved _]]]]]]]:=Prior.
     rewrite (PCPortRegisters.PCPortRegisters.carry v PCPortRegisters.PCPortRegisters.Arch _ (view_root before)). exact Saved. }
   split.
   + move=> Lt. destruct k.
     * unfold PCPortHistory.PCPortHistory.stages. rewrite !ltn0. repeat split; by move=> //.
     * change (is_true (k<w)) in Lt. have [older [old [before [Packet [Stages _]]]]]:=Prior.
       apply (PCPortHistory.PCPortHistory.advance f t j i w pc TJ JI IW before v).
       -- move: Packet=> [A [B [C1 [D [E G]]]]].
          have N : k=w -> is_zero (Store.acc 8856%num (lane_store before))=false.
          { move=> Same. subst k. by rewrite ltnn in Lt. }
          exact (conj A (conj B (conj C1 (conj D (conj E (conj G N)))))).
       -- exact (Stages (ltnW Lt)).
   + split;first exact Link. split;last exact Prior. exact (PCPortCursor.PCPortCursor.transition v pc Lookup Eval Next Link).
Qed.
End Stages.
Definition supported choices inputs :=
 exists f t j i w (pc:nat->bits), t<j /\ j<i /\ i<w /\ R.input_count inputs=w.+3 /\
 PCPortHistory.PCPortHistory.canonical (pc w.+2) /\
 P.assumptions_along generated_lo_circuit choices inputs (scope f t j i w pc).
Theorem at_ex choices inputs result state :
 generated_lo_run choices inputs=Some result -> supported choices inputs ->
 C.state_at [::] (C.final_state result)=Some state ->
 Store.acc 76614%num (C.current_values state)=Store.acc 11601%num (C.current_values state).
Proof.
 move=> Run [f [t [j [i [w [pc [a [b [c [len [canon track]]]]]]]]]]] Root.
 have Hist:=run f t j i w pc a b c choices inputs result Run track.
 rewrite len in Hist. have [p1 [s1 [u [_ [_ [Now [_ Prev]]]]]]]:=Hist.
 have [p0 [s0 [wb [_ [_ [_ [_ Old]]]]]]]:=Prev.
 have [older [input [ex [_ [Stages _]]]]]:=Old.
 have [_ [_ [PC _]]]:=Stages (leqnn w).
 rewrite (view_root u) in Root. rewrite -(Some_inj Root).
 change (Store.acc 76614%num (lane_store u)=Store.acc 11601%num (lane_store u)).
 rewrite (EventPortDelay.EventPortDelay.pc ex wb u) (Now (ltn0Sn _)) (PC c (leqnn _)) fitted_twice.
 exact (PCPortHistory.PCPortHistory.signed _ canon).
Qed.
Print Assumptions at_ex.
End EventPortOrigin.
