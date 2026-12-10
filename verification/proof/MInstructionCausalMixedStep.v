From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionLedgerFUCause MInstructionCaptureFUCause ReferenceMArchitecturalPCStep RFPhaseMixedMAllComparisonTrace RFPhaseMixedMULComparisonDivisionTrace RFPhaseMixedMULComparisonImmediateTrace RFPhaseMixedMULComparisonTrace RFPhaseMixedMULTrace RFPhaseMULPolicy RFPhaseComparisonPolicy RFPhaseImmediateComparisonPolicy RFPhaseDIVUPolicy RFPhaseREMUPolicy RFPhaseDIVUWPolicy RFPhaseREMUWPolicy RFPhaseREMPolicy RFPhaseREMWPolicy RFPhaseDIVWPolicy RFPhaseDIVPolicy.
Module MInstructionCausalMixedStep.
Module Cause:=MInstructionLedgerFUCause.MInstructionLedgerFUCause.
Module C:=MInstructionCaptureFUCause.MInstructionCaptureFUCause.
Module D:=MInstructionFamilyDecode.MInstructionFamilyDecode.
Module F:=ReferenceMInstructionFields.ReferenceMInstructionFields.
Module Trace:=RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.
Module Old:=RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.
Module Base:=RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.
Module Compare:=RFPhaseMixedMULComparisonTrace.RFPhaseMixedMULComparisonTrace.
Module Mul:=RFPhaseMixedMULTrace.RFPhaseMixedMULTrace.
Module MP:=RFPhaseMULPolicy.RFPhaseMULPolicy.
Module CP:=RFPhaseComparisonPolicy.RFPhaseComparisonPolicy.
Module IP:=RFPhaseImmediateComparisonPolicy.RFPhaseImmediateComparisonPolicy.
Module K:=MULThreeViewReceiptResult.MULThreeViewReceiptResult.
Module DU:=RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.
Module RU:=RFPhaseREMUPolicy.RFPhaseREMUPolicy.
Module DWU:=RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.
Module RWU:=RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.
Module SR:=RFPhaseREMPolicy.RFPhaseREMPolicy.
Module RW:=RFPhaseREMWPolicy.RFPhaseREMWPolicy.
Module DW:=RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.
Module SD:=RFPhaseDIVPolicy.RFPhaseDIVPolicy.
Module R:=RFPhaseTraceInduction.RFPhaseTraceInduction.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module PC:=ReferenceMArchitecturalPCStep.ReferenceMArchitecturalPCStep.
Module PS:=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
(* This is the known, exact arithmetic discrepancy of signed DIV's reference
   model. For the other twelve M operations this proposition is vacuous. *)
Definition reference_compatible op(after:Store.t):Prop:=
 op=D.OpDIV ->
 ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.exceptional_pair
 (Store.acc 20102%num after)(Store.acc 22466%num after)=false.
Lemma multiply_included k before after kind:
 is_zero(Store.acc(F.guard(K.operation kind))after)=false ->
 Store.acc 7879%num before=from_nat 3 2 ->Trace.allowed k before after.
Proof.
 move=>Active FU. apply Trace.old_step_included. apply Old.old_step_included.
 unfold Base.allowed,IP.policy,Compare.allowed,CP.policy,Mul.allowed,MP.policy.
 left. left. right. exists kind. exact(conj Active FU).
Qed.
Lemma division_included k before after:
 Trace.division_event before after ->Trace.allowed k before after.
Proof.
 move=>Event. apply(proj2(Trace.all_division_cases k before after)). right;exact Event.
Qed.
(* Exhaustive dispatch over the operation datatype, not a software whitelist
   assumption. The FU premise below is discharged by the actual capture cause
   in selected_capture_step; it is not a caller premise of that theorem. *)
Theorem selected_event_included k before after op:
 is_zero(Store.acc(F.guard op)after)=false ->
 Store.acc 7879%num before=from_nat 3 2 ->
 reference_compatible op after ->Trace.allowed k before after.
Proof.
 move=>Active FU Compatible. destruct op.
 - exact(multiply_included k before after K.KMUL Active FU).
 - exact(multiply_included k before after K.KMULH Active FU).
 - exact(multiply_included k before after K.KMULHSU Active FU).
 - exact(multiply_included k before after K.KMULHU Active FU).
 - have Pair:=Compatible(Logic.eq_refl D.OpDIV).
   apply division_included. unfold Trace.division_event,Old.division_event,Trace.added_event,
   DU.divu_event,RU.remu_event,DWU.remu_event,RWU.remu_event,SR.rem_event,RW.rem_event,DW.divw_event,SD.div_event. tauto.
 - apply division_included. unfold Trace.division_event,Old.division_event,Trace.added_event,
   DU.divu_event,RU.remu_event,DWU.remu_event,RWU.remu_event,SR.rem_event,RW.rem_event,DW.divw_event,SD.div_event. tauto.
 - apply division_included. unfold Trace.division_event,Old.division_event,Trace.added_event,
   DU.divu_event,RU.remu_event,DWU.remu_event,RWU.remu_event,SR.rem_event,RW.rem_event,DW.divw_event,SD.div_event. tauto.
 - apply division_included. unfold Trace.division_event,Old.division_event,Trace.added_event,
   DU.divu_event,RU.remu_event,DWU.remu_event,RWU.remu_event,SR.rem_event,RW.rem_event,DW.divw_event,SD.div_event. tauto.
 - exact(multiply_included k before after K.KMULW Active FU).
 - apply division_included. unfold Trace.division_event,Old.division_event,Trace.added_event,
   DU.divu_event,RU.remu_event,DWU.remu_event,RWU.remu_event,SR.rem_event,RW.rem_event,DW.divw_event,SD.div_event. tauto.
 - apply division_included. unfold Trace.division_event,Old.division_event,Trace.added_event,
   DU.divu_event,RU.remu_event,DWU.remu_event,RWU.remu_event,SR.rem_event,RW.rem_event,DW.divw_event,SD.div_event. tauto.
 - apply division_included. unfold Trace.division_event,Old.division_event,Trace.added_event,
   DU.divu_event,RU.remu_event,DWU.remu_event,RWU.remu_event,SR.rem_event,RW.rem_event,DW.divw_event,SD.div_event. tauto.
 - apply division_included. unfold Trace.division_event,Old.division_event,Trace.added_event,
   DU.divu_event,RU.remu_event,DWU.remu_event,RWU.remu_event,SR.rem_event,RW.rem_event,DW.divw_event,SD.div_event. tauto.
Qed.
(* Recover the actual owner and source internally. Both normal and substituted
   fault branches are conclusions. The immediately preceding RF induction
   hypothesis comes from this same supported ledger, not another run or a
   supplied RF/PC equality. No caller FU, owner or slot premise is needed. *)
Theorem selected_capture_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op
 (Evaluate:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1):
 R.supported Trace.allowed Ledger ->
 is_zero(Store.acc(F.guard op)(L.lane_store after))=false ->
 reference_compatible op(L.lane_store after) ->
 exists owner enqueue source,
 T.checker_token(T.advance_tokens k(L.lane_store before)tokens)=Some owner /\
 enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 D.pattern op(Store.acc 3388%num source) /\
 (C.frontend_clear source ->
  Trace.allowed k(L.lane_store before)(L.lane_store after) /\
  R.supported Trace.allowed(ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate) /\
  (is_zero(Store.acc 1297%num(L.lane_store after))=true ->
   RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state after))) /\
 (~C.frontend_clear source ->Store.acc 7879%num(L.lane_store before)=from_nat 3 3).
Proof.
 move=>Supported Active Compatible.
 have[owner[enqueue[source[Slot[Earlier[Capture[Pattern[Value Clear]]]]]]]]:=
 Cause.selected_capture_fu choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Active.
 have Previous:is_zero(Store.acc 1297%num(L.lane_store before))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state before).
 { exact(Trace.ledger_phase_relation choices k s0 tokens stores events Ledger Supported older i0 before). }
 exists owner,enqueue,source.
 split;first exact Slot. split;first exact Earlier. split;first exact Capture. split;first exact Pattern.
 split.
 - move=>Normal. have FU:=proj2 Clear Normal.
   have Allowed:=selected_event_included k(L.lane_store before)(L.lane_store after)op Active FU Compatible.
   split;first exact Allowed. split.
   + exact(@R.supported_next choices Trace.allowed k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate Supported Allowed).
   + move=>Reset. exact(Trace.active_handler choices k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset Allowed Previous).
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
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (next:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(F.guard op)(L.lane_store after))=false ->
 exists owner enqueue source,
 T.checker_token(T.advance_tokens k(L.lane_store before)tokens)=Some owner /\
 enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 D.pattern op(Store.acc 3388%num source) /\
 (Store.acc 7879%num(L.lane_store before)=from_nat 3 2 <->C.frontend_clear source) /\
 Store.acc 14718%num(L.lane_store next)=
 if is_zero(Store.acc 8902%num(L.lane_store after))then
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(L.lane_store after))(from_nat 3 4))
 else PS.reset_pc.
Proof.
 move=>Evaluate Active.
 have[owner[enqueue[source[Slot[Earlier[Capture[Pattern[Value Clear]]]]]]]]:=
 Cause.selected_capture_fu choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Active.
 exists owner,enqueue,source.
 split;first exact Slot. split;first exact Earlier. split;first exact Capture. split;first exact Pattern.
 split;first exact Clear.
 exact(PC.selected_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)s0 i1 s1 i2 s2 after next op Active).
Qed.
Print Assumptions selected_event_included.
Print Assumptions selected_capture_step.
Print Assumptions selected_capture_pc_origin.
End MInstructionCausalMixedStep.
