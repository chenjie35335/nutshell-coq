From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionLedgerFUCause MInstructionCaptureFUCause ReferenceMArchitecturalPCStep RFPhaseMixedMAllComparisonTrace RFPhaseMixedMULComparisonDivisionTrace RFPhaseMixedMULComparisonImmediateTrace RFPhaseMixedMULComparisonTrace RFPhaseMixedMULTrace RFPhaseMULPolicy RFPhaseComparisonPolicy RFPhaseImmediateComparisonPolicy RFPhaseDIVUPolicy RFPhaseREMUPolicy RFPhaseDIVUWPolicy RFPhaseREMUWPolicy RFPhaseREMPolicy RFPhaseREMWPolicy RFPhaseDIVWPolicy RFPhaseDIVPolicy.
Module MInstructionCausalMixedStep.



























Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
(* This is the known, exact arithmetic discrepancy of signed DIV's reference
   model. For the other twelve M operations this proposition is vacuous. *)
Definition reference_compatible op(after:Store.t):Prop:=
 op=NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIV ->
 ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.exceptional_pair
 (Store.acc 20102%num after)(Store.acc 22466%num after)=false.
Lemma multiply_included k before after kind:
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard(NutProof.MULThreeViewReceiptResult.MULThreeViewReceiptResult.operation kind))after)=false ->
 Store.acc 7879%num before=from_nat 3 2 ->NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed k before after.
Proof.
 move=>Active FU. apply NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.old_step_included. apply NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.old_step_included.
 unfold NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.allowed,NutProof.RFPhaseImmediateComparisonPolicy.RFPhaseImmediateComparisonPolicy.policy,NutProof.RFPhaseMixedMULComparisonTrace.RFPhaseMixedMULComparisonTrace.allowed,NutProof.RFPhaseComparisonPolicy.RFPhaseComparisonPolicy.policy,NutProof.RFPhaseMixedMULTrace.RFPhaseMixedMULTrace.allowed,NutProof.RFPhaseMULPolicy.RFPhaseMULPolicy.policy.
 left. left. right. exists kind. exact(conj Active FU).
Qed.
Lemma division_included k before after:
 NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.division_event before after ->NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed k before after.
Proof.
 move=>Event. apply(proj2(NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.all_division_cases k before after)). right;exact Event.
Qed.
(* Exhaustive dispatch over the operation datatype, not a software whitelist
   assumption. The FU premise below is discharged by the actual capture cause
   in selected_capture_step; it is not a caller premise of that theorem. *)
Theorem selected_event_included k before after op:
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)after)=false ->
 Store.acc 7879%num before=from_nat 3 2 ->
 reference_compatible op after ->NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed k before after.
Proof.
 move=>Active FU Compatible. destruct op.
 - exact(multiply_included k before after NutProof.MULThreeViewReceiptResult.MULThreeViewReceiptResult.KMUL Active FU).
 - exact(multiply_included k before after NutProof.MULThreeViewReceiptResult.MULThreeViewReceiptResult.KMULH Active FU).
 - exact(multiply_included k before after NutProof.MULThreeViewReceiptResult.MULThreeViewReceiptResult.KMULHSU Active FU).
 - exact(multiply_included k before after NutProof.MULThreeViewReceiptResult.MULThreeViewReceiptResult.KMULHU Active FU).
 - have Pair:=Compatible(Logic.eq_refl NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIV).
   apply division_included. unfold NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.division_event,NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.division_event,NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.added_event,
   NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.divu_event,NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.remu_event,NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.remu_event,NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.remu_event,NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.rem_event,NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.rem_event,NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.divw_event,NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.div_event. tauto.
 - apply division_included. unfold NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.division_event,NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.division_event,NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.added_event,
   NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.divu_event,NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.remu_event,NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.remu_event,NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.remu_event,NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.rem_event,NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.rem_event,NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.divw_event,NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.div_event. tauto.
 - apply division_included. unfold NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.division_event,NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.division_event,NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.added_event,
   NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.divu_event,NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.remu_event,NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.remu_event,NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.remu_event,NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.rem_event,NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.rem_event,NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.divw_event,NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.div_event. tauto.
 - apply division_included. unfold NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.division_event,NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.division_event,NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.added_event,
   NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.divu_event,NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.remu_event,NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.remu_event,NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.remu_event,NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.rem_event,NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.rem_event,NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.divw_event,NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.div_event. tauto.
 - exact(multiply_included k before after NutProof.MULThreeViewReceiptResult.MULThreeViewReceiptResult.KMULW Active FU).
 - apply division_included. unfold NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.division_event,NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.division_event,NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.added_event,
   NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.divu_event,NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.remu_event,NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.remu_event,NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.remu_event,NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.rem_event,NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.rem_event,NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.divw_event,NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.div_event. tauto.
 - apply division_included. unfold NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.division_event,NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.division_event,NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.added_event,
   NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.divu_event,NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.remu_event,NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.remu_event,NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.remu_event,NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.rem_event,NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.rem_event,NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.divw_event,NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.div_event. tauto.
 - apply division_included. unfold NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.division_event,NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.division_event,NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.added_event,
   NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.divu_event,NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.remu_event,NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.remu_event,NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.remu_event,NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.rem_event,NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.rem_event,NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.divw_event,NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.div_event. tauto.
 - apply division_included. unfold NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.division_event,NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.division_event,NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.added_event,
   NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.divu_event,NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.remu_event,NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.remu_event,NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.remu_event,NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.rem_event,NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.rem_event,NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.divw_event,NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.div_event. tauto.
Qed.
(* Recover the actual owner and source internally. Both normal and substituted
   fault branches are conclusions. The immediately preceding RF induction
   hypothesis comes from this same supported ledger, not another run or a
   supplied RF/PC equality. No caller FU, owner or slot premise is needed. *)
Theorem selected_capture_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op
 (Evaluate:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1):
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed Ledger ->
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 reference_compatible op(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) ->
 exists owner enqueue source,
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\
 enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num source) /\
 (NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear source ->
  NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) /\
  NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed(ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate) /\
  (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
   RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))) /\
 (~NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear source ->Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 3).
Proof.
 move=>Supported Active Compatible.
 have[owner[enqueue[source[Slot[Earlier[Capture[Pattern[Value Clear]]]]]]]]:=
 NutProof.MInstructionLedgerFUCause.MInstructionLedgerFUCause.selected_capture_fu choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Active.
 have Previous:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before).
 { exact(NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.ledger_phase_relation choices k s0 tokens stores events Ledger Supported older i0 before). }
 exists owner,enqueue,source.
 split;first exact Slot. split;first exact Earlier. split;first exact Capture. split;first exact Pattern.
 split.
 - move=>Normal. have FU:=proj2 Clear Normal.
   have Allowed:=selected_event_included k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)op Active FU Compatible.
   split;first exact Allowed. split.
   + exact(@NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported_next choices NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate Supported Allowed).
   + move=>Reset. exact(NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.active_handler choices k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset Allowed Previous).
 - move=>NotNormal.
   case Fault:(is_zero(Store.acc 50659%num source))in Value.
   + exfalso. apply NotNormal. exact(proj1 Clear Value).
   + exact Value.
Qed.
(* The same selected actual M edge also fixes its reference PC successor.
   This is the reference-side transition only; cross-processor PC agreement
   still needs an architectural joint invariant and is not assumed here. *)
Theorem selected_capture_pc_origin choices k older i0 s0 i1 s1 i2 s2 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (next:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists owner enqueue source,
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\
 enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num source) /\
 (Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 <->NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear source) /\
 Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store next)=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))then
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))(from_nat 3 4))
 else NutProof.ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Evaluate Active.
 have[owner[enqueue[source[Slot[Earlier[Capture[Pattern[Value Clear]]]]]]]]:=
 NutProof.MInstructionLedgerFUCause.MInstructionLedgerFUCause.selected_capture_fu choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Active.
 exists owner,enqueue,source.
 split;first exact Slot. split;first exact Earlier. split;first exact Capture. split;first exact Pattern.
 split;first exact Clear.
 exact(NutProof.ReferenceMArchitecturalPCStep.ReferenceMArchitecturalPCStep.selected_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)s0 i1 s1 i2 s2 after next op Active).
Qed.
Print Assumptions selected_event_included.
Print Assumptions selected_capture_step.
Print Assumptions selected_capture_pc_origin.
End MInstructionCausalMixedStep.
