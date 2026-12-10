From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CommitPCContract ReferenceArchitecturalPCStep ReferenceArchitecturalPCBindings RFPhaseCorrespondence JALNormalRFCompatibility JALRNormalRFCompatibility JALRFWriteCompatibility JALRRFWriteCompatibility PipelineResetCoherence EXWBCheckerTokenHistory ActualRegisterLane ParameterizedRFTransitionCone.
Module JumpPCRFJointFrontier.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.
Module B:=ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.
Module PC:=CommitPCContract.CommitPCContract.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module DM:=DUTRFSharedMetadata.DUTRFSharedMetadata.
Module RM:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module RB:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* A pre-state mutual invariant: WB is the NEXT checker instruction, so it
   corresponds to reference NEXT PC9699, not reference current PC14718.
   This is an induction state component. It is not an environment condition.
   Its preservation requires the actual architectural instruction-owner debt
   maintained across IBF halfword/carry and redirects. *)
Definition frontier {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states)(tokens:T.tokens):Prop:=
 forall owner,T.wb_token tokens=Some owner ->
 low 64(PC.pc_sign_extension39(Store.acc 7919%num(A.lane_store view)))=
 low 64(Store.acc 9699%num(C.next_registers(V.view_state view))).
Definition joint {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states)(tokens:T.tokens):Prop:=
 (is_zero(Store.acc 1297%num(A.lane_store view))=true ->RF.state_relation(V.view_state view)) /\frontier view tokens.
Theorem initialize choices reset_inputs initial k inputs states
 (view:V.edge_view choices(F.Cycle k)initial inputs states):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 R.eval_module choices(F.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 joint view H.empty_tokens.
Proof.
 move=>Init Eval. split.
 - move=>_. exact(RF.first_evaluation_relation choices reset_inputs initial k inputs states view Init Eval).
 - move=>owner Slot. discriminate Slot.
Qed.
Theorem consume_pc choices p0 p1 older i0 s0 i1 s1 tokens owner
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 frontier before tokens ->T.wb_token tokens=Some owner ->
 low 64(Store.acc 8601%num(A.lane_store after))=low 64(Store.acc 14718%num(A.lane_store after)).
Proof.
 move=>Frontier Slot.
 have Carry:=A.lane_current_carry after 9699%num 64 8903%num B.decl_prefix B.decl_suffix(V.view_state before)(V.view_root before)B.decl_split B.decl_after B.pending_frame.
 rewrite(PC.checker_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after)
  (ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.actual_pc after)Carry(low_low _ (leqnn 64)).
 exact(Frontier owner Slot).
Qed.
Theorem normal_jal_lane choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:V.edge_view choices(F.Cycle k)older i0 s0)(after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1)p d:
 joint before tokens ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 33018%num(A.lane_store after))=false ->
 Store.acc 7879%num(A.lane_store before)=from_nat 3 0 ->
 is_zero(Store.acc 1297%num(A.lane_store after))=true ->
 List.In p DM.lanes ->List.In d RB.lanes ->P.rf_index p=RM.lane_index(RB.lane_reference d) ->
 (Store.acc(P.rf_register p)(A.lane_store after)=Store.acc(RM.current_register(RB.lane_reference d))(C.next_registers(V.view_state after)) <->
 (if (P.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after))) && is_zero(Store.acc 33088%num(A.lane_store after))then
 low 64(LoFirrtl.addB_ext(Store.acc 8601%num(A.lane_store after))(from_nat 3 4))=Store.acc(P.rf_register p)(A.lane_store before)else True)).
Proof.
 move=>[Previous Frontier] Eval Selected Unit Reset PMember DMember Index.
 have[owner[Slot NoReset]]:=JALRFWriteCompatibility.JALRFWriteCompatibility.selected_owner_reset choices k older i0 s0 i1 s1 tokens stores events Ledger before after Eval Selected.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle k)older i0 s0 before.
 change((if is_zero(Store.acc 7922%num(A.lane_store before))then T.wb_token tokens else None)=Some owner)in Slot.
 rewrite CheckerReset NoReset in Slot.
 have PCMatch:=consume_pc choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 tokens owner before after Frontier Slot.
 have Exact:=JALNormalRFCompatibility.JALNormalRFCompatibility.actual_lane_iff choices k older i0 s0 i1 s1 tokens stores events Ledger before after p d Eval Selected Unit Reset Previous PMember DMember Index.
 rewrite Exact /JALNormalRFCompatibility.JALNormalRFCompatibility.lane_condition.
 case:(P.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after)));last reflexivity.
 case:(is_zero(Store.acc 33088%num(A.lane_store after)));first reflexivity.
 split;move=>_;[exact I|exact PCMatch].
Qed.
Theorem normal_jalr_lane choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:V.edge_view choices(F.Cycle k)older i0 s0)(after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1)p d:
 joint before tokens ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 32893%num(A.lane_store after))=false ->
 Store.acc 7879%num(A.lane_store before)=from_nat 3 0 ->
 is_zero(Store.acc 1297%num(A.lane_store after))=true ->
 List.In p DM.lanes ->List.In d RB.lanes ->P.rf_index p=RM.lane_index(RB.lane_reference d) ->
 (Store.acc(P.rf_register p)(A.lane_store after)=Store.acc(RM.current_register(RB.lane_reference d))(C.next_registers(V.view_state after)) <->
 (if (P.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after))) && is_zero(Store.acc 32968%num(A.lane_store after))then
 low 64(LoFirrtl.addB_ext(Store.acc 8601%num(A.lane_store after))(from_nat 3 4))=Store.acc(P.rf_register p)(A.lane_store before)else True)).
Proof.
 move=>[Previous Frontier] Eval Selected Unit Reset PMember DMember Index.
 have[owner[Slot NoReset]]:=JALRRFWriteCompatibility.JALRRFWriteCompatibility.selected_owner_reset choices k older i0 s0 i1 s1 tokens stores events Ledger before after Eval Selected.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle k)older i0 s0 before.
 change((if is_zero(Store.acc 7922%num(A.lane_store before))then T.wb_token tokens else None)=Some owner)in Slot.
 rewrite CheckerReset NoReset in Slot.
 have PCMatch:=consume_pc choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 tokens owner before after Frontier Slot.
 have Exact:=JALRNormalRFCompatibility.JALRNormalRFCompatibility.actual_lane_iff choices k older i0 s0 i1 s1 tokens stores events Ledger before after p d Eval Selected Unit Reset Previous PMember DMember Index.
 rewrite Exact /JALRNormalRFCompatibility.JALRNormalRFCompatibility.lane_condition.
 case:(P.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after)));last reflexivity.
 case:(is_zero(Store.acc 32968%num(A.lane_store after)));first reflexivity.
 split;move=>_;[exact I|exact PCMatch].
Qed.
Print Assumptions normal_jalr_lane.
End JumpPCRFJointFrontier.
