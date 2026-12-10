From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMSetPCBindings ReferenceIMCSRGuardExclusion ReferenceSLLWGuardExclusion DecoderMaskDisjoint DecoderMaskSemantics BooleanNodeZero RFWriteCone MscratchWriteOwnerZero.
From NutProof Require ReferenceMSetPC.
Module ReferenceIMSequentialSetPC.
Module B:=ReferenceMSetPCBindings.ReferenceMSetPCBindings.
Module IM:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module R:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module Old:=ReferenceMSetPC.ReferenceMSetPC.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.

Ltac member:=cbn[B.statements List.In];tauto.
Definition bru_rows:= [::R.row_33018;R.row_32893;R.row_32868;R.row_32843;R.row_32818;R.row_32793;R.row_32768;R.row_32743].
Definition bru_ids:=map R.class_id bru_rows.
Definition sequential_rows:=filter(fun r=>R.class_id r \notin bru_ids)IM.im_rows.
Definition control_rows:= [::R.row_33018;R.row_32893;R.row_32868;R.row_32843;R.row_32818;R.row_32793;R.row_32768;R.row_32743;R.row_26832;R.row_26805;R.row_26790;R.row_26736;R.row_26682;R.row_21070;R.row_20870].
Lemma row_count:size sequential_rows= 63.
Proof. vm_compute;reflexivity. Qed.
Lemma sequential_identities:all(fun r=>R.guard_id r==R.class_id r)sequential_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma disjoint:all(fun selected=>all(fun target=>
 andB(G.literal32 selected)(G.mask32 target)!=andB(G.literal32 target)(G.mask32 selected))control_rows)sequential_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ordinary_masks:all(fun r=>(low 2(G.mask32 r)==ones 2)&&(low 2(G.literal32 r)==ones 2))sequential_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma control_members:List.Forall(fun r=>List.In r R.all_rows)control_rows.
Proof. unfold control_rows;repeat(apply List.Forall_cons;[cbn[R.all_rows List.In];tauto|]);constructor. Qed.
Local Opaque IM.im_rows R.all_rows.
Lemma sequential_members r:List.In r sequential_rows ->List.In r R.all_rows.
Proof.
 move=>Member. apply List.filter_In in Member as[IMMember _].
 exact(proj1(List.Forall_forall _ _)IM.members r IMMember).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc sequential_rows bru_rows bru_ids IM.im_rows R.all_rows.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma compare_false_class_false target:
 List.In target R.all_rows ->Store.acc(R.guard_id target)(L.lane_store view)=[::false] ->
 Store.acc(R.class_id target)(L.lane_store view)=[::false].
Proof.
 move=>Member FalseCompare. case Shape:(R.and_other target)=>[other|].
 - have Pending:List.In(R.class_statement target)(R.row_statements target).
   { unfold R.row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold R.class_statement in Pending. rewrite Shape in Pending.
   have Equation:=R.node_equation view target _ _ Member Pending.
   have TL:=G.actual_type target view(R.guard_id target)Member(or_introl Logic.eq_refl).
   have TR:=G.actual_type target view other Member ltac:(unfold R.type_targets;rewrite Shape;right;right;left;reflexivity).
   exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](V.view_types view)(L.lane_store view)(R.class_id target)(R.guard_id target)other TL TR(or_introl FalseCompare)Equation).
 - have Same:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ R.simple_classes Member.
   rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.
Lemma excludes_control selected target:
 List.In selected sequential_rows ->List.In target control_rows ->
 is_zero(Store.acc(R.class_id selected)(L.lane_store view))=false ->
 is_zero(Store.acc(R.class_id target)(L.lane_store view))=true.
Proof.
 move=>Member Target Active.
 have SM:=sequential_members selected Member.
 have TM:=proj1(List.Forall_forall _ _)control_members target Target.
 have SI:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ sequential_identities Member.
 move/eqP:SI=>SI.
 have Pattern:=G.selected_pattern selected view SM ltac:(rewrite SI;exact Active).
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ disjoint Member.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table Target.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)R.facts target TM.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::]_ _ (R.mask_id target)14936%num 32(R.mask_width target)(R.mask_bits target)MB MS
  (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(R.node_equation view target _ _ TM(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(R.mask_id target)(L.lane_store view))= 32 by rewrite MV P.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::]_ _ (R.guard_id target)(R.mask_id target)32(R.literal_width target)(R.literal_bits target)LB LS Size MT(R.node_equation view target _ _ TM(or_intror(or_introl Logic.eq_refl))).
 have FalseCompare:Store.acc(R.guard_id target)(L.lane_store view)=[::false].
 { case Match:(zext(32-R.literal_width target)(R.literal_bits target)==Store.acc(R.mask_id target)(L.lane_store view))in Compare;last exact Compare.
   have Other:=G.selected_pattern target view TM ltac:(rewrite Compare;reflexivity).
   have[W1 _]:=proj1(List.Forall_forall _ _)G.padded selected SM.
   have[W2 _]:=proj1(List.Forall_forall _ _)G.padded target TM.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 14936%num(L.lane_store view)))(G.mask32 selected)(G.mask32 target)(size_low _ _)W1 W2.
   rewrite Pattern Other in Cross. rewrite Cross eqxx in Different. discriminate Different. }
 by rewrite(compare_false_class_false target TM FalseCompare).
Qed.
Lemma selected_low2 selected:List.In selected sequential_rows ->
 is_zero(Store.acc(R.class_id selected)(L.lane_store view))=false ->low 2(Store.acc 14936%num(L.lane_store view))=ones 2.
Proof.
 move=>Member Active.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ sequential_identities Member.
 move/eqP:Identity=>Identity.
 have Pattern:=G.selected_pattern selected view(sequential_members selected Member)ltac:(rewrite Identity;exact Active).
 have /andP[/eqP Mask /eqP Literal]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ordinary_masks Member.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2(low 32(Store.acc 14936%num(L.lane_store view)))(G.mask32 selected)(G.literal32 selected)Mask Pattern.
 rewrite(low_low _(erefl true:2<=32))Literal in Low. exact Low.
Qed.
Theorem selected_setpc_clear selected:
 List.In selected sequential_rows ->is_zero(Store.acc(R.class_id selected)(L.lane_store view))=false ->
 is_zero(Store.acc 15249%num(L.lane_store view))=true.
Proof.
 move=>Member Active.
 have Guard33018:=excludes_control selected R.row_33018 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32962:=Old.skip view 32962%num 33018%num ((@Eref VarOrder.T (33085%num))) ((@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard33018) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Logic.eq_refl true)).
 have Guard32893:=excludes_control selected R.row_32893 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32873:=Old.skip view 32873%num 32893%num ((@Eref VarOrder.T (32963%num))) ((@Eref VarOrder.T (32962%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32893) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32962)).
 have Guard32868:=excludes_control selected R.row_32868 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32848:=Old.skip view 32848%num 32868%num ((@Eref VarOrder.T (32874%num))) ((@Eref VarOrder.T (32873%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32868) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32873)).
 have Guard32843:=excludes_control selected R.row_32843 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32823:=Old.skip view 32823%num 32843%num ((@Eref VarOrder.T (32849%num))) ((@Eref VarOrder.T (32848%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32843) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32848)).
 have Guard32818:=excludes_control selected R.row_32818 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32798:=Old.skip view 32798%num 32818%num ((@Eref VarOrder.T (32824%num))) ((@Eref VarOrder.T (32823%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32818) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32823)).
 have Guard32793:=excludes_control selected R.row_32793 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32773:=Old.skip view 32773%num 32793%num ((@Eref VarOrder.T (32799%num))) ((@Eref VarOrder.T (32798%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32793) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32798)).
 have Guard32768:=excludes_control selected R.row_32768 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear32748:=Old.skip view 32748%num 32768%num ((@Eref VarOrder.T (32774%num))) ((@Eref VarOrder.T (32773%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32768) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32773)).
 have Guard32743:=excludes_control selected R.row_32743 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear26833:=Old.skip view 26833%num 32743%num ((@Eref VarOrder.T (32749%num))) ((@Eref VarOrder.T (32748%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32743) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32748)).
 have Guard26832:=excludes_control selected R.row_26832 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear26819:=Old.skip view 26819%num 26832%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26833%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26832) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26833)).
 have Guard26816:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.disabled_false view.
 have Clear26806:=Old.skip view 26806%num 26816%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26819%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26816) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26819)).
 have Guard26805:=excludes_control selected R.row_26805 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear26793:=Old.skip view 26793%num 26805%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26806%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26805) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26806)).
 have Guard26790:=excludes_control selected R.row_26790 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear26737:=Old.skip view 26737%num 26790%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26793%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26790) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26793)).
 have Guard26736:=excludes_control selected R.row_26736 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear26683:=Old.skip view 26683%num 26736%num ((@Eref VarOrder.T (26738%num))) ((@Eref VarOrder.T (26737%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26736) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26737)).
 have Guard26682:=excludes_control selected R.row_26682 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear21071:=Old.skip view 21071%num 26682%num ((@Eref VarOrder.T (26684%num))) ((@Eref VarOrder.T (26683%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26682) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26683)).
 have Guard21070:=excludes_control selected R.row_21070 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear20871:=Old.skip view 20871%num 21070%num ((@Eref VarOrder.T (21072%num))) ((@Eref VarOrder.T (21071%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard21070) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear21071)).
 have Guard20870:=excludes_control selected R.row_20870 Member ltac:(cbn[control_rows List.In];tauto)Active.
 have Clear15249:=Old.skip view 15249%num 20870%num ((@Eref VarOrder.T (20872%num))) ((@Eref VarOrder.T (20871%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard20870) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear20871)).
 exact Clear15249.
Qed.
End Actual.
Print Assumptions selected_setpc_clear.
End ReferenceIMSequentialSetPC.
