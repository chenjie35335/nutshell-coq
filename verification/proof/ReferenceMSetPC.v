From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMSetPCBindings ReferenceMGuardExclusion ReferenceMInstructionFields RFWriteCone MscratchWriteOwnerZero.
Module ReferenceMSetPC.








Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=cbn[NutProof.ReferenceMSetPCBindings.ReferenceMSetPCBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma skip sink guard left right:
 LoFormalExpr.LoFormalExpr.invalid_free (@Emux VarOrder.T (@Eref VarOrder.T guard) left right)=true ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)left right))NutProof.ReferenceMSetPCBindings.ReferenceMSetPCBindings.statements ->
 is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(LoCircuit.LoCircuit.value right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true ->
 is_zero(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Free Member Guard Zero.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMSetPCBindings.ReferenceMSetPCBindings.actual_node view _ _ Member)Free.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard in Value.
 rewrite Value. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 destruct(LoFirrtl.type_of_fexpr left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));
 destruct(LoFirrtl.type_of_fexpr right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity.
 - exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Zero).
 - exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Zero).
Qed.
Theorem selected_setpc_clear op:
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 15249%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Active.
 have Guard33018:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear32962:=skip 32962%num 33018%num ((@Eref VarOrder.T (33085%num))) ((@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard33018) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Logic.eq_refl true)).
 have Guard32893:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear32873:=skip 32873%num 32893%num ((@Eref VarOrder.T (32963%num))) ((@Eref VarOrder.T (32962%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32893) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32962)).
 have Guard32868:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear32848:=skip 32848%num 32868%num ((@Eref VarOrder.T (32874%num))) ((@Eref VarOrder.T (32873%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32868) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32873)).
 have Guard32843:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear32823:=skip 32823%num 32843%num ((@Eref VarOrder.T (32849%num))) ((@Eref VarOrder.T (32848%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32843) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32848)).
 have Guard32818:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear32798:=skip 32798%num 32818%num ((@Eref VarOrder.T (32824%num))) ((@Eref VarOrder.T (32823%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32818) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32823)).
 have Guard32793:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear32773:=skip 32773%num 32793%num ((@Eref VarOrder.T (32799%num))) ((@Eref VarOrder.T (32798%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32793) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32798)).
 have Guard32768:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear32748:=skip 32748%num 32768%num ((@Eref VarOrder.T (32774%num))) ((@Eref VarOrder.T (32773%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32768) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32773)).
 have Guard32743:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear26833:=skip 26833%num 32743%num ((@Eref VarOrder.T (32749%num))) ((@Eref VarOrder.T (32748%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32743) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear32748)).
 have Guard26832:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear26819:=skip 26819%num 26832%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26833%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26832) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26833)).
 have Guard26816:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.disabled_false view.
 have Clear26806:=skip 26806%num 26816%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26819%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26816) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26819)).
 have Guard26805:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear26793:=skip 26793%num 26805%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26806%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26805) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26806)).
 have Guard26790:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear26737:=skip 26737%num 26790%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26793%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26790) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26793)).
 have Guard26736:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear26683:=skip 26683%num 26736%num ((@Eref VarOrder.T (26738%num))) ((@Eref VarOrder.T (26737%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26736) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26737)).
 have Guard26682:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear21071:=skip 21071%num 26682%num ((@Eref VarOrder.T (26684%num))) ((@Eref VarOrder.T (26683%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26682) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear26683)).
 have Guard21070:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear20871:=skip 20871%num 21070%num ((@Eref VarOrder.T (21072%num))) ((@Eref VarOrder.T (21071%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard21070) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear21071)).
 have Guard20870:=NutProof.ReferenceMGuardExclusion.ReferenceMGuardExclusion.excludes_row op NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity) ltac:(destruct op;vm_compute;reflexivity) Active.
 have Clear15249:=skip 15249%num 20870%num ((@Eref VarOrder.T (20872%num))) ((@Eref VarOrder.T (20871%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard20870) ltac:(rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;exact (Clear20871)).
 exact Clear15249.
Qed.
End Actual.
Print Assumptions selected_setpc_clear.
End ReferenceMSetPC.
