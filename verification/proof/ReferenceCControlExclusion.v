From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceCSequentialSetPC CRegisterAddReferenceExclusion ReferenceMSetPCBindings ReferenceSLLWGuardExclusion DecoderMaskDisjoint DecoderMaskSemantics BooleanNodeZero.
Module ReferenceCControlExclusion.
Definition selected_rows:=[::ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790].
Definition control_rows:=ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows.
Lemma selected_members r:List.In r selected_rows ->List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. intro Member. have Members:List.Forall(fun r=>List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)selected_rows.
 { unfold selected_rows;repeat(apply List.Forall_cons;[cbn[ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows List.In];tauto|]);constructor. }
 exact(proj1(List.Forall_forall _ _)Members r Member). Qed.
Lemma control_members:List.Forall(fun r=>List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)control_rows.
Proof. exact ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_members. Qed.
Lemma disjoint:all(fun selected=>all(fun target=>
 (ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected==ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id target)||
 (andB(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 selected)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 target)!=andB(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 target)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 selected)))control_rows)selected_rows=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc selected_rows control_rows ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma compare_false_class_false target:
 List.In target ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id target)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id target)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Member FalseCompare. case Shape:(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.and_other target)=>[other|].
 - have Pending:List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement target)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements target).
   { unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement in Pending. rewrite Shape in Pending.
   have Equation:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view target _ _ Member Pending.
   have TL:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type target view(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id target)Member(or_introl Logic.eq_refl).
   have TR:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type target view other Member ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.type_targets;rewrite Shape;right;right;left;reflexivity).
   exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id target)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id target)other TL TR(or_introl FalseCompare)Equation).
 - have Same:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.simple_classes Member.
   rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.
Lemma excludes_control selected target:
 List.In selected selected_rows ->List.In target control_rows ->
 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected!=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id target ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id target)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Member Target DifferentId Active.
 have SM:=selected_members selected Member.
 have TM:=proj1(List.Forall_forall _ _)control_members target Target.
 have CompareActive:=CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view selected SM Active.
 have Pattern:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern selected view SM CompareActive.
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ disjoint Member.
 have Certificate:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table Target.
 move/negbTE:DifferentId=>DifferentId. rewrite DifferentId orFb in Certificate.
 have Different:=Certificate.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.facts target TM.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::]_ _ (ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id target)14936%num 32(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width target)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits target)MB MS
  (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view target _ _ TM(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id target)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 32 by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::]_ _ (ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id target)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id target)32(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width target)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits target)LB LS Size MT(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view target _ _ TM(or_intror(or_introl Logic.eq_refl))).
 have FalseCompare:Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id target)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { case Match:(zext(32-ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width target)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits target)==Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id target)(ActualRegisterLane.ActualRegisterLane.lane_store view))in Compare;last exact Compare.
   have Other:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern target view TM ltac:(rewrite Compare;reflexivity).
   have[W1 _]:=proj1(List.Forall_forall _ _)ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.padded selected SM.
   have[W2 _]:=proj1(List.Forall_forall _ _)ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.padded target TM.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 selected)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 target)(size_low _ _)W1 W2.
   rewrite Pattern Other in Cross. rewrite Cross eqxx in Different. discriminate Different. }
 by rewrite(compare_false_class_false target TM FalseCompare).
Qed.
End Actual.
End ReferenceCControlExclusion.
