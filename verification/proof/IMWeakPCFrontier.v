From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require NutCoreModel JumpPCRFJointFrontier PCWidthObservation CommitPCContract ReferenceArchitecturalPCStep ReferenceArchitecturalPCBindings RFPhaseCorrespondence.
Module IMWeakPCFrontier.
Module J:=JumpPCRFJointFrontier.JumpPCRFJointFrontier.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module PC:=CommitPCContract.CommitPCContract.
Module Width:=PCWidthObservation.PCWidthObservation.
Module Ref:=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.
Module B:=ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Definition canonical39 word:Prop:=low 64 word=PC.pc_sign_extension39(low 39 word).
Definition low_frontier {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)tokens:Prop:=
 forall owner,T.wb_token tokens=Some owner ->low 39(Store.acc 7919%num(A.lane_store view))=low 39(Store.acc 9699%num(C.next_registers(V.view_state view))).
Definition weak_joint {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)tokens:Prop:=
 (is_zero(Store.acc 1297%num(A.lane_store view))=true ->RF.state_relation(V.view_state view)) /\
 (is_zero(Store.acc 1297%num(A.lane_store view))=true ->low_frontier view tokens).
Lemma extension_low39 word:size word= 39 ->low 39(PC.pc_sign_extension39 word)=word.
Proof.
 move=>W. by rewrite(Width.actual_extension_is_sext word W)/sext(@low_size_cat 39 _ _ W).
Qed.
Lemma canonical_extension word:size word= 39 ->canonical39(PC.pc_sign_extension39 word).
Proof.
 move=>W. unfold canonical39.
 rewrite -{1}(PC.pc_sign_extension_width word)low_size(extension_low39 word W). reflexivity.
Qed.
Lemma canonical_low64 a b:low 64 a=low 64 b ->(canonical39 a<->canonical39 b).
Proof.
 move=>Same. have Low:=f_equal(low 39)Same.
 rewrite !(low_low _ (erefl true:39<=64))in Low.
 unfold canonical39. by rewrite Same Low.
Qed.
Theorem reference_carry choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 14718%num(A.lane_store after)=low 64(Store.acc 9699%num(C.next_registers(V.view_state before))).
Proof.
 have Carry:=A.lane_current_carry after 9699%num 64 8903%num B.decl_prefix B.decl_suffix(V.view_state before)(V.view_root before)B.decl_split B.decl_after B.pending_frame.
 by rewrite(Ref.actual_pc after)Carry.
Qed.
Theorem strong_from_observed_canonical choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)tokens:
 low_frontier before tokens ->canonical39(Store.acc 14718%num(A.lane_store after)) ->J.frontier before tokens.
Proof.
 move=>Low Canonical owner Slot.
 have WBWidth:=Width.wb_pc_input_width choices p0 older i0 s0 before.
 have Match:=Low owner Slot.
 have WBNormal:low 39(Store.acc 7919%num(A.lane_store before))=Store.acc 7919%num(A.lane_store before)by rewrite -WBWidth low_size.
 rewrite WBNormal in Match.
 have Carry:=reference_carry choices p0 p1 older i0 s0 i1 s1 before after.
 unfold canonical39 in Canonical. rewrite Carry !(low_low _ (erefl true:39<=64))(low_low _ (leqnn 64))in Canonical.
 rewrite -{1}(PC.pc_sign_extension_width(Store.acc 7919%num(A.lane_store before)))low_size Match.
 symmetry. exact Canonical.
Qed.
(* Full64 upgrade is exact, not a silently assumed cross-model PC equality.
   At an actual observed owner the remaining condition is only the signed39
   bit format of its reference CURRENT PC. No dormant/terminal WB is tested. *)
Theorem strong_iff_observed_canonical choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)tokens owner:
 low_frontier before tokens ->T.wb_token tokens=Some owner ->
 (J.frontier before tokens<->canonical39(Store.acc 14718%num(A.lane_store after))).
Proof.
 move=>Low Slot. split.
 - move=>Strong. have Same:=J.consume_pc choices p0 p1 older i0 s0 i1 s1 tokens owner before after Strong Slot.
   apply(proj1(canonical_low64 _ _ Same)).
   rewrite(PC.checker_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after).
   exact(canonical_extension _(Width.wb_pc_input_width choices p0 older i0 s0 before)).
 - exact(strong_from_observed_canonical choices p0 p1 older i0 s0 i1 s1 before after tokens Low).
Qed.
(* The assertion-45 consumer can use this only when its real observation
   enable supplies a live owner; no canonical test is needed for other views. *)
Theorem observed_match_iff_canonical choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)tokens owner:
 low_frontier before tokens ->T.wb_token tokens=Some owner ->
 (low 64(Store.acc 8601%num(A.lane_store after))=low 64(Store.acc 14718%num(A.lane_store after)) <->canonical39(Store.acc 14718%num(A.lane_store after))).
Proof.
 move=>Low Slot. split.
 - move=>Same. apply(proj1(canonical_low64 _ _ Same)).
   rewrite(PC.checker_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after).
   exact(canonical_extension _(Width.wb_pc_input_width choices p0 older i0 s0 before)).
 - move=>Canonical. have Strong:=strong_from_observed_canonical choices p0 p1 older i0 s0 i1 s1 before after tokens Low Canonical.
   exact(J.consume_pc choices p0 p1 older i0 s0 i1 s1 tokens owner before after Strong Slot).
Qed.
Theorem upgrade_joint choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)tokens:
 weak_joint before tokens ->is_zero(Store.acc 1297%num(A.lane_store before))=true ->
 canonical39(Store.acc 14718%num(A.lane_store after)) ->J.joint before tokens.
Proof.
 move=>[RFBefore Low]Reset Canonical. split;first exact RFBefore.
 exact(strong_from_observed_canonical choices p0 p1 older i0 s0 i1 s1 before after tokens(Low Reset)Canonical).
Qed.
Theorem initialize choices reset_inputs initial k inputs states
 (view:V.edge_view choices(F.Cycle k)initial inputs states):
 R.eval_module choices F.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 R.eval_module choices(F.Cycle k)1[::NutCoreModel.lo_module_0]0%num[::]initial inputs false=Some states ->
 weak_joint view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens.
Proof.
 move=>Init Eval. have[Previous _]:=J.initialize choices reset_inputs initial k inputs states view Init Eval.
 split;first exact Previous. move=>Reset owner Slot. discriminate Slot.
Qed.
Print Assumptions strong_iff_observed_canonical.
End IMWeakPCFrontier.
