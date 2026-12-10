From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceBitwiseGuardExclusionBindings ReferenceRFBitwiseBindings ReferenceRFBitwiseInstruction ReferenceRFActiveEffectBindings ReferenceMemoryInstructionView DecoderMaskSelectedLow DecoderMaskMismatchProjection DecoderMaskProjection ReferenceBitwiseGuardExclusionTypes UIntForwardingFacts.
Module PlainCompressedGuards.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Definition compressed_rows:=[::row_25246;row_25391;row_25536;row_23511;row_23665;row_23817;row_23905;row_24204;row_24549;row_24778;row_25087;row_25100;row_25679;row_25755;row_25830;row_25944;row_26061;row_26176;row_26257;row_26351;row_26383;row_26510;row_26604;row_26682;row_26736;row_26790;row_26805;row_26832;row_26844;row_27167;row_27562;row_27790].
Lemma compressed_members : List.Forall(fun r=>List.In r all_rows)compressed_rows.
Proof. unfold compressed_rows;repeat(apply List.Forall_cons;[cbn [all_rows List.In];tauto|]);constructor. Qed.
Lemma compressed_different : all(fun r=>low 2(zext(32-literal_width r)(literal_bits r)) != andB [::true;true](low 2(zext(32-mask_width r)(mask_bits r))))compressed_rows=true.
Proof. vm_compute. reflexivity. Qed.
Lemma compressed_compare_false r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In r compressed_rows -> low 2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros RM Low. have Member:=proj1(List.Forall_forall _ _) compressed_members r RM.
 have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts r Member.
 exact(DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] _ _ (mask_id r)(guard_id r)(14936%num) 32 2 (mask_width r)(mask_bits r)(literal_width r)(literal_bits r) [::true;true]
 Logic.eq_refl MB MS LB LS (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)
 (node_equation view r _ _ Member (or_introl Logic.eq_refl))
 (node_equation view r _ _ Member (or_intror(or_introl Logic.eq_refl))) Low (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ compressed_different RM)).
Qed.
Theorem compressed_guard_false r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In r compressed_rows -> low 2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros RM Low. have FalseCompare:=compressed_compare_false r view RM Low.
 have Member:=proj1(List.Forall_forall _ _) compressed_members r RM.
 case Shape:(and_other r)=>[other|].
 - have Pending:List.In(class_statement r)(row_statements r).
   { unfold row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold class_statement in Pending. rewrite Shape in Pending.
   have Equation:=node_equation view r _ _ Member Pending.
   have LeftType:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.actual_type r view (guard_id r) Member (or_introl Logic.eq_refl).
   have RightType:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.actual_type r view other Member ltac:(unfold type_targets;rewrite Shape;right;right;left;reflexivity).
   have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Equation Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
   rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
   cbn[LoFirrtl.ebinop_op] in Value. rewrite ?zext0 in Value.
   change(Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc other(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Value.
   rewrite FalseCompare UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB in Value.
   exact Value.
 - have Same:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.
Print Assumptions compressed_guard_false.
End PlainCompressedGuards.
