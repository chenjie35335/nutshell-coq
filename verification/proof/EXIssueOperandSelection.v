From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require EXIssueRFReplay EXIssueWriterExclusion DUTForwardingSelectedWriter DUTRFForwardedOperands.
Module EXIssueOperandSelection.
Definition source_index right store := to_nat (Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) store).
Definition selected_writer store right ex wb : Prop :=
 if ex then ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer store (7680%num) (7588%num) (7586%num) (source_index right store)
 else if wb then
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer store (7568%num) (7476%num) (7474%num) (source_index right store) /\
 ~ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer store (7680%num) (7588%num) (7586%num) (source_index right store)
 else source_index right store=0 \/ ~EXIssueWriterExclusion.EXIssueWriterExclusion.resident_pipeline_writer store (source_index right store).
Theorem recorded_selected_writer choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id store, stores id=Some store -> forall right ex wb,
 Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right) store=[::ex] ->
 Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right) store=[::wb] ->
 selected_writer store right ex wb.
Proof.
 intros History id store At right ex wb EX WB.
 have Prefix:=EXIssueRFReplay.EXIssueRFReplay.recorded_issue_prefix choices k states tokens stores History id store At.
 destruct Prefix as [older [inputs [past_states [past_tokens [past_stores [view [Past [Same Capture]]]]]]]]. subst store.
 destruct ex.
 - have [_ [_ Writer]]:=DUTForwardingSelectedWriter.DUTForwardingSelectedWriter.ex_flag_has_resident_writer view right EX.
   exact Writer.
 - destruct wb.
   + have [_ [_ Writer]]:=DUTForwardingSelectedWriter.DUTForwardingSelectedWriter.wb_flag_has_resident_writer view right WB.
     split; first exact Writer.
     exact (DUTWBForwardingWriterExclusion.DUTWBForwardingWriterExclusion.wb_selected_excludes_ex view right EX WB).
   + change (source_index right (ActualRegisterLane.ActualRegisterLane.lane_store view)=0 \/ ~EXIssueWriterExclusion.EXIssueWriterExclusion.resident_pipeline_writer (ActualRegisterLane.ActualRegisterLane.lane_store view) (source_index right (ActualRegisterLane.ActualRegisterLane.lane_store view))).
     have [Left Right]:=EXIssueWriterExclusion.EXIssueWriterExclusion.recorded_issue_exclusion choices k states tokens stores History id _ At.
     destruct (Nat.eq_dec (source_index right (ActualRegisterLane.ActualRegisterLane.lane_store view)) 0) as [Zero|Nonzero].
     * left. exact Zero.
     * right. have Positive:0<source_index right (ActualRegisterLane.ActualRegisterLane.lane_store view).
       { destruct (source_index right (ActualRegisterLane.ActualRegisterLane.lane_store view)).
         - exfalso. apply Nonzero. reflexivity.
         - reflexivity. }
       destruct right.
       -- exact (Right EX WB Positive).
       -- exact (Left EX WB Positive).
Qed.
Theorem recorded_register_operands choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id store, stores id=Some store ->
 exists ex1 wb1 ex2 wb2,
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits store ex1 wb1 ex2 wb2 /\
 selected_writer store false ex1 wb1 /\ selected_writer store true ex2 wb2 /\
 (Store.acc (8103%num) store=[::false] -> Store.acc (8326%num) store=DUTRFForwardedOperands.DUTRFForwardedOperands.forwarded ex1 wb1 store false) /\
 (Store.acc (8102%num) store=[::false] -> Store.acc (8325%num) store=DUTRFForwardedOperands.DUTRFForwardedOperands.forwarded ex2 wb2 store true).
Proof.
 intros History id store At.
 have Prefix:=EXIssueRFReplay.EXIssueRFReplay.recorded_issue_prefix choices k states tokens stores History id store At.
 destruct Prefix as [older [inputs [past_states [past_tokens [past_stores [view [Past [Same Capture]]]]]]]]. subst store.
 have [ex1 [wb1 [ex2 [wb2 [Flags [Left Right]]]]]]:=DUTRFForwardedOperands.DUTRFForwardedOperands.actual_register_source_operands _ _ _ _ _ view.
 have [E1 [W1 [E2 W2]]]:=Flags.
 exists ex1,wb1,ex2,wb2. split; first exact Flags.
 split; first exact (recorded_selected_writer choices k states tokens stores History id _ At false ex1 wb1 E1 W1).
 split; first exact (recorded_selected_writer choices k states tokens stores History id _ At true ex2 wb2 E2 W2).
 exact (conj Left Right).
Qed.
Print Assumptions recorded_selected_writer.
Print Assumptions recorded_register_operands.
End EXIssueOperandSelection.
