From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CSRProofSupportMscratchProfile CSRProofSupportMscratchProfileViews CSRProofSupportMscratchProfileStep CSRProofSupportMscratchFilteredState CSRProofSupportMscratchInitialRelation CSRProofSupportMscratchOldStateTransport CSRProofSupportMscratchRegisterCommit CSRResetBubbles MscratchActualStep MscratchObservationTiming MscratchRegisterBindings MscratchHistoryFrames CheckerValidInitialization.
Module CSRProofSupportMscratchFilteredHistory.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Lemma reference_carry choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc 9683%num (ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 Store.acc 9683%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)).
Proof.
 exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 9683%num 64 8903%num
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_after
 (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame 9683%num MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_initial_known)).
Qed.
Lemma invalid_zero_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 9772%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 9683%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 9683%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 intros Invalid Zero. rewrite CSRProofSupportMscratchRegisterCommit.CSRProofSupportMscratchRegisterCommit.actual_reference_next.
 case Reset:(is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have InvalidBit:is_zero(Store.acc 9772%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Invalid.
 rewrite (ReferenceMscratchBranches.ReferenceMscratchBranches.invalid_holds view InvalidBit)
 CSRProofSupportMscratchOldStateTransport.CSRProofSupportMscratchOldStateTransport.actual_reference_old Zero. reflexivity.
Qed.
Lemma initial_current_zero choices initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 /\
 Store.acc 9683%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 intro Initialize.
 have [root [Root [Dut Reference]]]:=CSRProofSupportMscratchInitialRelation.CSRProofSupportMscratchInitialRelation.initialized_next_registers_agree choices initial_inputs initial Initialize.
 have DutCarry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 41899%num 64 41545%num
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_suffix root Root
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_after MscratchHistoryFrames.MscratchHistoryFrames.dut_pending_frame.
 have ReferenceCarry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 9683%num 64 8903%num
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_suffix root Root
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_after
 (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame 9683%num MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_initial_known).
 split;[by rewrite DutCarry|by rewrite ReferenceCarry].
Qed.
Theorem profiled_history_filtered choices k states tokens origin events previous_store current_store :
 CSRProofSupportMscratchProfile.CSRProofSupportMscratchProfile.profiled_history choices k states tokens origin events previous_store current_store ->
 CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.invariant states previous_store current_store.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events previous_store v0 v1 History IH Support Evaluate].
 - exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root view). split;first reflexivity.
   have [_ CurrentZero]:=initial_current_zero choices initial_inputs initial k inputs states view Initialize.
   have Bubble:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices initial_inputs initial (LoFormalExpr.LoFormalExpr.Cycle k) inputs states view Initialize.
   rewrite (invalid_zero_next view Bubble CurrentZero).
   unfold CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.expected.
   by case: (is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - destruct IH as [root [Root [Current PreviousNext]]].
   rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) in Root. have Same:=Some_inj Root. subst root.
   have Carry:=reference_carry choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1.
   rewrite PreviousNext in Carry.
   exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root v1). split;first reflexivity.
   destruct previous_store as [past_store|].
   + have [oldcycle [ancestor [oldinputs [oldstates [middleinputs [oldtokens [oldorigin [oldevents [dut [middle [Cycle [Joint [PastStore MiddleStore]]]]]]]]]]]]]:=
     CSRProofSupportMscratchProfileViews.CSRProofSupportMscratchProfileViews.previous_snapshot choices k s0 tokens origin events past_store (ActualRegisterLane.ActualRegisterLane.lane_store v0) History.
     rewrite PastStore MiddleStore in Carry Support.
     rewrite MiddleStore.
     case R2:(is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store v1))).
     * case R1:(is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store middle))).
       -- case R0:(is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))).
          ++ have Event:=Support R0 R1 R2.
             have OldIH:LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))=
             Store.acc 14660%num (ActualRegisterLane.ActualRegisterLane.lane_store v1).
             { rewrite CSRProofSupportMscratchOldStateTransport.CSRProofSupportMscratchOldStateTransport.actual_reference_old Carry.
               by rewrite /CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.expected R1 R0. }
             have DutReset:is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))=true by rewrite -(CSRResetBubbles.CSRResetBubbles.resets_equal dut).
             have Update:=CSRProofSupportMscratchProfileStep.CSRProofSupportMscratchProfileStep.paired_event_update choices oldcycle oldstates oldtokens oldorigin oldevents ancestor oldinputs _ _ _ _ dut v1 Joint DutReset R2 Event OldIH.
             rewrite /CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.expected R2 R1
             (MscratchObservationTiming.MscratchObservationTiming.dut_current_two_views choices _ _ _ _ _ _ _ dut middle).
             symmetry. exact Update.
          ++ have DutReset:is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))=false by rewrite -(CSRResetBubbles.CSRResetBubbles.resets_equal dut).
             have Bubble:=CSRResetBubbles.CSRResetBubbles.preceding_reset_bubble choices _ _ _ _ _ _ _ _ _ _ dut middle v1 (or_introl DutReset).
             have ReferenceZero:Store.acc 9683%num (ActualRegisterLane.ActualRegisterLane.lane_store v1)=zeros 64.
             { rewrite Carry /CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.expected R1 R0. reflexivity. }
             rewrite (invalid_zero_next v1 Bubble ReferenceZero) /CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.expected R2 R1
             (MscratchObservationTiming.MscratchObservationTiming.dut_current_two_views choices _ _ _ _ _ _ _ dut middle)
             (MscratchActualStep.MscratchActualStep.reset dut DutReset). reflexivity.
       -- have MiddleReset:is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store middle))=false by rewrite -(CSRResetBubbles.CSRResetBubbles.resets_equal middle).
          have Bubble:=CSRResetBubbles.CSRResetBubbles.preceding_reset_bubble choices _ _ _ _ _ _ _ _ _ _ dut middle v1 (or_intror MiddleReset).
          have ReferenceZero:Store.acc 9683%num (ActualRegisterLane.ActualRegisterLane.lane_store v1)=zeros 64.
          { rewrite Carry /CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.expected R1. reflexivity. }
          rewrite (invalid_zero_next v1 Bubble ReferenceZero) /CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.expected R2 R1. reflexivity.
     * rewrite CSRProofSupportMscratchRegisterCommit.CSRProofSupportMscratchRegisterCommit.actual_reference_next R2
       /CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.expected R2. reflexivity.
   + have [ii [initial [samples [first [Initialize FirstStore]]]]]:=
     CSRProofSupportMscratchProfileViews.CSRProofSupportMscratchProfileViews.first_snapshot choices k s0 tokens origin events (ActualRegisterLane.ActualRegisterLane.lane_store v0) History.
     have [DutZero _]:=initial_current_zero choices ii initial k samples s0 first Initialize.
     have [_ Bubble]:=CSRResetBubbles.CSRResetBubbles.first_two_bubbles choices ii initial k samples s0 _ i1 s1 first v1 Initialize.
     have ReferenceZero:Store.acc 9683%num (ActualRegisterLane.ActualRegisterLane.lane_store v1)=zeros 64.
     { rewrite Carry /CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.expected.
       by case: (is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store v0))). }
     rewrite (invalid_zero_next v1 Bubble ReferenceZero).
     have CurrentDutZero:Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store v0)=zeros 64 by rewrite FirstStore.
     rewrite /CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.expected CurrentDutZero.
     by case: (is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store v1)));case: (is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Qed.
Print Assumptions profiled_history_filtered.
End CSRProofSupportMscratchFilteredHistory.
