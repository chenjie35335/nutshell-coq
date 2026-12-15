From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMSetPCBindings ReferenceIMCSRGuardExclusion ReferenceSLLWGuardExclusion DecoderMaskDisjoint DecoderMaskSemantics BooleanNodeZero RFWriteCone MscratchWriteOwnerZero.
From NutProof Require ReferenceMSetPC PlainCompressedGuards.
Module ReferenceCSequentialSetPC.

Ltac member:=cbn[ReferenceMSetPCBindings.ReferenceMSetPCBindings.statements List.In];tauto.
Definition bru_rows:= [::ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743].
Definition bru_ids:=map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id bru_rows.

Definition control_rows:= [::ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870].
(* Fourteen concrete compressed classes whose masks exclude every
   explicit-PC control guard. This is a partial compressed coverage set. *)
Definition sequential_rows:= [::ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25246;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25391;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25536;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23665;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25087;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25100;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25830;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562].
Lemma row_count:size sequential_rows= 14.
Proof. reflexivity. Qed.
Lemma sequential_identities:all(fun r=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r==ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)sequential_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma disjoint:all(fun selected=>all(fun target=>
 andB(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 selected)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 target)!=andB(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 target)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 selected))control_rows)sequential_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma compressed_masks:all(fun r=>(low 2(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 r)==ones 2)&&(low 2(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 r)!=ones 2))sequential_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma control_members:List.Forall(fun r=>List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)control_rows.
Proof. unfold control_rows;repeat(apply List.Forall_cons;[cbn[ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows List.In];tauto|]);constructor. Qed.
Local Opaque ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Lemma sequential_members r:List.In r sequential_rows ->List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof.
 move=>Member.
 have Members:List.Forall(fun r=>List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)sequential_rows.
 { unfold sequential_rows;repeat(apply List.Forall_cons;[cbn[ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows List.In];tauto|]);constructor. }
 exact(proj1(List.Forall_forall _ _)Members r Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc sequential_rows bru_rows bru_ids ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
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
 List.In selected sequential_rows ->List.In target control_rows ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id target)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Member Target Active.
 have SM:=sequential_members selected Member.
 have TM:=proj1(List.Forall_forall _ _)control_members target Target.
 have SI:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ sequential_identities Member.
 move/eqP:SI=>SI.
 have Pattern:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern selected view SM ltac:(rewrite SI;exact Active).
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ disjoint Member.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table Target.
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
Lemma selected_low2 selected:List.In selected sequential_rows ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2.
Proof.
 move=>Member Active.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ sequential_identities Member.
 move/eqP:Identity=>Identity.
 have Pattern:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern selected view(sequential_members selected Member)ltac:(rewrite Identity;exact Active).
 have /andP[/eqP Mask Literal]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ compressed_masks Member.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 selected)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 selected)Mask Pattern.
 rewrite(low_low _(erefl true:2<=32)) in Low. by rewrite Low.
Qed.
Theorem selected_setpc_clear selected:
 List.In selected sequential_rows ->is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 15249%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Member Active.
 have Guard33018:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32962:=ReferenceMSetPC.ReferenceMSetPC.skip view 32962%num 33018%num ((@Eref VarOrder.T (33085%num))) ((@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard33018) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Logic.eq_refl true)).
 have Guard32893:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32873:=ReferenceMSetPC.ReferenceMSetPC.skip view 32873%num 32893%num ((@Eref VarOrder.T (32963%num))) ((@Eref VarOrder.T (32962%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32893) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32962)).
 have Guard32868:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32848:=ReferenceMSetPC.ReferenceMSetPC.skip view 32848%num 32868%num ((@Eref VarOrder.T (32874%num))) ((@Eref VarOrder.T (32873%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32868) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32873)).
 have Guard32843:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32823:=ReferenceMSetPC.ReferenceMSetPC.skip view 32823%num 32843%num ((@Eref VarOrder.T (32849%num))) ((@Eref VarOrder.T (32848%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32843) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32848)).
 have Guard32818:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32798:=ReferenceMSetPC.ReferenceMSetPC.skip view 32798%num 32818%num ((@Eref VarOrder.T (32824%num))) ((@Eref VarOrder.T (32823%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32818) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32823)).
 have Guard32793:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32773:=ReferenceMSetPC.ReferenceMSetPC.skip view 32773%num 32793%num ((@Eref VarOrder.T (32799%num))) ((@Eref VarOrder.T (32798%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32793) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32798)).
 have Guard32768:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32748:=ReferenceMSetPC.ReferenceMSetPC.skip view 32748%num 32768%num ((@Eref VarOrder.T (32774%num))) ((@Eref VarOrder.T (32773%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32768) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32773)).
 have Guard32743:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear26833:=ReferenceMSetPC.ReferenceMSetPC.skip view 26833%num 32743%num ((@Eref VarOrder.T (32749%num))) ((@Eref VarOrder.T (32748%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32743) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32748)).
 have Guard26832:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear26819:=ReferenceMSetPC.ReferenceMSetPC.skip view 26819%num 26832%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26833%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26832) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26833)).
 have Guard26816:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.disabled_false view.
 have Clear26806:=ReferenceMSetPC.ReferenceMSetPC.skip view 26806%num 26816%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26819%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26816) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26819)).
 have Guard26805:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear26793:=ReferenceMSetPC.ReferenceMSetPC.skip view 26793%num 26805%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26806%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26805) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26806)).
 have Guard26790:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear26737:=ReferenceMSetPC.ReferenceMSetPC.skip view 26737%num 26790%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26793%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26790) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26793)).
 have Guard26736:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear26683:=ReferenceMSetPC.ReferenceMSetPC.skip view 26683%num 26736%num ((@Eref VarOrder.T (26738%num))) ((@Eref VarOrder.T (26737%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26736) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26737)).
 have Guard26682:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear21071:=ReferenceMSetPC.ReferenceMSetPC.skip view 21071%num 26682%num ((@Eref VarOrder.T (26684%num))) ((@Eref VarOrder.T (26683%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26682) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26683)).
 have Guard21070:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear20871:=ReferenceMSetPC.ReferenceMSetPC.skip view 20871%num 21070%num ((@Eref VarOrder.T (21072%num))) ((@Eref VarOrder.T (21071%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard21070) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear21071)).
 have Guard20870:=excludes_control selected ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear15249:=ReferenceMSetPC.ReferenceMSetPC.skip view 15249%num 20870%num ((@Eref VarOrder.T (20872%num))) ((@Eref VarOrder.T (20871%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard20870) ltac:(rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear20871)).
 exact Clear15249.
Qed.
End Actual.
End ReferenceCSequentialSetPC.
