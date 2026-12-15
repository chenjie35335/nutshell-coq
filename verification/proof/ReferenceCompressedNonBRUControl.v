From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceCSequentialSetPC CControlReferencePatterns CRegisterAddReferenceExclusion IMCPCSuccessorReceipts.
Module ReferenceCompressedNonBRUControl.











Definition ordinary_rows:=[::NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870].
Lemma ordinary_masks:all(fun r=>(low 2(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 r)==ones 2)&&(low 2(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 r)==ones 2))ordinary_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ordinary_members:List.Forall(fun r=>List.In r NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)ordinary_rows.
Proof. unfold ordinary_rows;repeat(apply List.Forall_cons;[cbn[NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows List.In];tauto|]);constructor. Qed.
Ltac member:=cbn[NutProof.ReferenceMSetPCBindings.ReferenceMSetPCBindings.statements List.In];tauto.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ordinary_rows.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma ordinary_clear row:
 List.In row ordinary_rows ->low 2(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2 ->is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Member Compressed. case Active:(is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Row:=proj1(List.Forall_forall _ _)ordinary_members row Member.
 have Compare:=CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view row Row Active.
 have Pattern:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern row view Row Compare.
 have/andP[/eqP Mask /eqP Literal]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ordinary_masks Member.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2(low 32(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)Mask Pattern.
 rewrite(low_low _ (erefl true:2<=32))Literal in Low. by rewrite Low eqxx in Compressed.
Qed.
Lemma compressed_control_clear op:
 NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc(NutProof.IMCCControlCapture.IMCCControlCapture.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>NonBRU. case Active:(is_zero(Store.acc(NutProof.IMCCControlCapture.IMCCControlCapture.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Pattern:=CControlReferencePatterns.CControlReferencePatterns.decoded_pattern view op Active.
 unfold NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_register_jump,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_branch,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_jump in NonBRU.
 change(RVCFamilyGuards.RVCFamilyGuards.guard(NutProof.CControlCaptureDecode.CControlCaptureDecode.O.family op)(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true)in Pattern.
 destruct op;cbn[NutProof.CControlCaptureDecode.CControlCaptureDecode.O.family]in Pattern;rewrite Pattern ?orTb ?orbT in NonBRU;discriminate NonBRU.
Qed.
Theorem control_clear:
 (forall row,List.In row NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows ->is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->is_zero(Store.acc 15249%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Off.
 have Guard33018:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear32962:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 32962%num 33018%num ((@Eref VarOrder.T (33085%num))) ((@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard33018) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Logic.eq_refl true)).
 have Guard32893:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear32873:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 32873%num 32893%num ((@Eref VarOrder.T (32963%num))) ((@Eref VarOrder.T (32962%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32893) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32962)).
 have Guard32868:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear32848:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 32848%num 32868%num ((@Eref VarOrder.T (32874%num))) ((@Eref VarOrder.T (32873%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32868) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32873)).
 have Guard32843:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear32823:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 32823%num 32843%num ((@Eref VarOrder.T (32849%num))) ((@Eref VarOrder.T (32848%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32843) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32848)).
 have Guard32818:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear32798:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 32798%num 32818%num ((@Eref VarOrder.T (32824%num))) ((@Eref VarOrder.T (32823%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32818) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32823)).
 have Guard32793:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear32773:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 32773%num 32793%num ((@Eref VarOrder.T (32799%num))) ((@Eref VarOrder.T (32798%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32793) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32798)).
 have Guard32768:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear32748:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 32748%num 32768%num ((@Eref VarOrder.T (32774%num))) ((@Eref VarOrder.T (32773%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32768) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32773)).
 have Guard32743:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear26833:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 26833%num 32743%num ((@Eref VarOrder.T (32749%num))) ((@Eref VarOrder.T (32748%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32743) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32748)).
 have Guard26832:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear26819:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 26819%num 26832%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26833%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26832) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26833)).
 have Guard26816:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.disabled_false view.
 have Clear26806:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 26806%num 26816%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26819%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26816) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26819)).
 have Guard26805:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear26793:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 26793%num 26805%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26806%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26805) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26806)).
 have Guard26790:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear26737:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 26737%num 26790%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26793%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26790) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26793)).
 have Guard26736:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear26683:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 26683%num 26736%num ((@Eref VarOrder.T (26738%num))) ((@Eref VarOrder.T (26737%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26736) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26737)).
 have Guard26682:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear21071:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 21071%num 26682%num ((@Eref VarOrder.T (26684%num))) ((@Eref VarOrder.T (26683%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26682) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26683)).
 have Guard21070:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear20871:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 20871%num 21070%num ((@Eref VarOrder.T (21072%num))) ((@Eref VarOrder.T (21071%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard21070) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear21071)).
 have Guard20870:=Off NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870 ltac:(cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto).
 have Clear15249:=NutProof.ReferenceMSetPC.ReferenceMSetPC.skip view 15249%num 20870%num ((@Eref VarOrder.T (20872%num))) ((@Eref VarOrder.T (20871%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard20870) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear20871)).
 exact Clear15249.
Qed.
Theorem actual_clear:
 low 2(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2 ->NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 15249%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Compressed NonBRU. apply control_clear. move=>row Member.
 cbn[NutProof.ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In]in Member. destruct Member as[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|Absent]]]]]]]]]]]]]]].
 - subst row. apply ordinary_clear;[cbn[ordinary_rows List.In];tauto|exact Compressed].
 - subst row. apply ordinary_clear;[cbn[ordinary_rows List.In];tauto|exact Compressed].
 - subst row. apply ordinary_clear;[cbn[ordinary_rows List.In];tauto|exact Compressed].
 - subst row. apply ordinary_clear;[cbn[ordinary_rows List.In];tauto|exact Compressed].
 - subst row. apply ordinary_clear;[cbn[ordinary_rows List.In];tauto|exact Compressed].
 - subst row. apply ordinary_clear;[cbn[ordinary_rows List.In];tauto|exact Compressed].
 - subst row. apply ordinary_clear;[cbn[ordinary_rows List.In];tauto|exact Compressed].
 - subst row. apply ordinary_clear;[cbn[ordinary_rows List.In];tauto|exact Compressed].
 - subst row. exact(compressed_control_clear NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CJ NonBRU).
 - subst row. exact(compressed_control_clear NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CJR NonBRU).
 - subst row. exact(compressed_control_clear NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CJALR NonBRU).
 - subst row. exact(compressed_control_clear NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBEQZ NonBRU).
 - subst row. exact(compressed_control_clear NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ NonBRU).
 - subst row. apply ordinary_clear;[cbn[ordinary_rows List.In];tauto|exact Compressed].
 - subst row. apply ordinary_clear;[cbn[ordinary_rows List.In];tauto|exact Compressed].
 - contradiction.
Qed.
End Actual.
Print Assumptions actual_clear.
End ReferenceCompressedNonBRUControl.
