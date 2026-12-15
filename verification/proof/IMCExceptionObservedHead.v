From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCCapturePCEven IMCPCObservedNormalNetSuccessorBoundary IMWeakPCFrontier IMStrictCheckerOwnerWindow PipelineResetCoherence.
From NutProof Require IMCExceptionTrapCoupled IMCExceptionOrdinaryEven.
Module IMCExceptionObservedHead.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.
Import IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
Import IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.
Import IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.
Import IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.

(* At an ordinary redirect establish the target law from that one
   retirement. No global condition on event bits or target parity. *)
Theorem ordinary_birth choices inputs initial before after records owner r debts :
 let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples inputs in
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num
   [::] [::] (head (LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole) true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
   1 [::lo_module_0] 0%num [::] (states choices before) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after) false=Some (states choices after) ->
 wb_event before=false -> retire_owner choices before=Some owner ->
 actual_receipt choices before owner=Some r -> Store.acc 46584%num (wires before)=[::true] ->
 carries_front choices initial whole after (retired_successor r) (Some r)
   [::] (low 39 (Store.acc 46586%num (wires before))) debts.
Proof.
 move=>whole Init Domain Startup Run Link Eval Ordinary Retire Receipt Redirect.
 have [issue [_ [_ [_ [_ [_ Target]]]]]]:=receipt_from_owner choices before owner r Receipt.
 left. split;first reflexivity. right. split.
 - apply IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.redirect_birth.
   + exists before,records,owner.
     exact(conj Run (conj Link (conj Eval (conj Retire (conj Receipt (conj Redirect (f_equal (low 39) Target))))))).
   + by rewrite (low_low _ (leqnn 39)) Target.
 - rewrite Target. exact(IMCExceptionOrdinaryEven.IMCExceptionOrdinaryEven.actual_even
     choices inputs initial before records owner r Init Domain Startup Ordinary Run Retire Receipt Redirect).
Qed.

Theorem actual_head choices initial whole current
 (state:coupled choices initial whole current) child tail owner :
 let j:=core _ _ _ _ state in
 is_zero (Store.acc 1297%num (wires current))=true ->
 IMCExceptionRouting.IMCExceptionRouting.routing choices initial whole ->
 cells _ _ _ _ _ j=child::tail ->
 cell_owner child=Some owner -> wb_observed choices initial whole current owner ->
 cell_pc child=low 39 (expected _ _ _ _ _ j).
Proof.
 move=>j Clear Boundary Shape Owner Observed.
 have [Ordinary|Fault]:=frontier _ _ _ _ state Clear.
 2:{ have Head:=exact_head _ _ _ _ _ _ _ _ Fault.
     rewrite /j in Shape. rewrite Shape in Head. exact Head. }
 rewrite /j in Shape. rewrite Shape /ordinary_front in Ordinary.
 case Last:(last_retired _ _ _ _ _ (core _ _ _ _ state))=>[r|] in Ordinary;last exact Ordinary.
 have [Expected [Normal|[Redirected Even]]]:=Ordinary.
 - have Member:List.In child (cells _ _ _ _ _ j) by rewrite /j Shape;left.
   have [_ [_ [_ [Binding _]]]]:=live_sources _ _ _ _ _ j child Member.
   have Actual:observed_capture choices initial whole current (capture_id child) (capture_store child).
   { exists owner. split;last exact Observed.
     exists (front_entry _ _ _ _ _ j),(front_last _ _ _ _ _ j),(front_origins _ _ _ _ _ j),
       (front_items _ _ _ _ _ j),(front_sources _ _ _ _ _ j),(owners _ _ _ _ _ j).
     exact(conj (frontend_history _ _ _ _ _ j) (Binding owner Owner)). }
   have PC:=IMCExceptionRouting.IMCExceptionRouting.routed_head _ _ _ _ _ _ _ _ _ Boundary Normal Actual.
   exact(Logic.eq_trans (Logic.eq_sym PC) (Logic.eq_sym Expected)).
 - have [first [_ [captured [records [_ [Run [Capture [_ [Source PC]]]]]]]]]:=Redirected.
   have Aligned:lsb (low 39 (retired_saved_target r))=false.
   { rewrite -PC /cell_pc Source.
     exact(IMCCapturePCEven.IMCCapturePCEven.actual_capture_low_even
       choices initial whole captured records Run Capture). }
   rewrite (Even Aligned) (low_low _ (leqnn 39)) in Expected.
   exact(Logic.eq_trans PC (Logic.eq_sym Expected)).
Qed.
(* Connect the observed owner to the real low-PC frontier used by
   both original PC45 and the MEPC/event comparisons. *)
Theorem frontier_at_checker choices initial whole before after records
 (state:coupled choices initial whole before) owner :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
  1 [::lo_module_0] 0%num [::] (states choices before) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after) false=Some (states choices after) ->
 IMCExceptionRouting.IMCExceptionRouting.routing choices initial whole ->
 is_zero (Store.acc 1297%num (wires after))=true ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner ->
 IMWeakPCFrontier.IMWeakPCFrontier.low_frontier (actual choices before) (tokens choices before) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token (tokens choices before)=Some owner.
Proof.
 move=>Run Link Eval Boundary Clear Checker.
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next
   choices initial whole before after records Run Link Eval.
 have Demand:wb_observed choices initial whole before owner.
 { exists after. eexists. exact(conj Future (conj Link (conj Checker Clear))). }
 rewrite (IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link) in Checker.
 case WBReset:(is_zero (Store.acc 7922%num
   (ActualRegisterLane.ActualRegisterLane.lane_store (actual choices before)))) in Checker;last discriminate Checker.
 have Core:is_zero (Store.acc 1297%num (wires before))=true.
 { have [_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices
    (LoFormalExpr.LoFormalExpr.Cycle (cycle choices before)) (previous choices before)
    (inputs choices before) (states choices before) (actual choices before).
   by rewrite /wires -Same. }
 pose j:=core _ _ _ _ state.
 have [c [rest [Cells [Stage PC]]]]:=writeback_source _ _ _ _ _ j owner Checker.
 have Cell:cell_owner c=Some owner by rewrite /cell_owner Stage.
 have Good:=actual_head choices initial whole before state c rest owner Core Boundary Cells Cell Demand.
 split;last exact Checker.
 move=>other Slot. rewrite PC Good. exact(expected_reference _ _ _ _ _ j).
Qed.
End IMCExceptionObservedHead.
