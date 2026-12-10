From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMSetPCBindings ReferenceAUIPCGuardExclusion ReferenceAUIPCInstructionFields RFWriteCone MscratchWriteOwnerZero.
From NutProof Require ReferenceMSetPC.
Module ReferenceAUIPCSetPC.
Module B:=ReferenceMSetPCBindings.ReferenceMSetPCBindings.
Module F:=ReferenceAUIPCInstructionFields.ReferenceAUIPCInstructionFields.
Module G:=ReferenceAUIPCGuardExclusion.ReferenceAUIPCGuardExclusion.
Module R:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module Old:=ReferenceMSetPC.ReferenceMSetPC.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=cbn[B.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem selected_setpc_clear:
 is_zero(Store.acc 33911%num(L.lane_store view))=false ->
 is_zero(Store.acc 15249%num(L.lane_store view))=true.
Proof.
 move=>Active.
 have Guard33018:=G.excludes_row R.row_33018 view ltac:(unfold R.all_rows;do 98 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32962:=Old.skip view 32962%num 33018%num ((@Eref VarOrder.T (33085%num))) ((@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard33018) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Logic.eq_refl true)).
 have Guard32893:=G.excludes_row R.row_32893 view ltac:(unfold R.all_rows;do 97 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32873:=Old.skip view 32873%num 32893%num ((@Eref VarOrder.T (32963%num))) ((@Eref VarOrder.T (32962%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32893) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32962)).
 have Guard32868:=G.excludes_row R.row_32868 view ltac:(unfold R.all_rows;do 96 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32848:=Old.skip view 32848%num 32868%num ((@Eref VarOrder.T (32874%num))) ((@Eref VarOrder.T (32873%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32868) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32873)).
 have Guard32843:=G.excludes_row R.row_32843 view ltac:(unfold R.all_rows;do 95 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32823:=Old.skip view 32823%num 32843%num ((@Eref VarOrder.T (32849%num))) ((@Eref VarOrder.T (32848%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32843) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32848)).
 have Guard32818:=G.excludes_row R.row_32818 view ltac:(unfold R.all_rows;do 94 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32798:=Old.skip view 32798%num 32818%num ((@Eref VarOrder.T (32824%num))) ((@Eref VarOrder.T (32823%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32818) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32823)).
 have Guard32793:=G.excludes_row R.row_32793 view ltac:(unfold R.all_rows;do 93 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32773:=Old.skip view 32773%num 32793%num ((@Eref VarOrder.T (32799%num))) ((@Eref VarOrder.T (32798%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32793) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32798)).
 have Guard32768:=G.excludes_row R.row_32768 view ltac:(unfold R.all_rows;do 92 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32748:=Old.skip view 32748%num 32768%num ((@Eref VarOrder.T (32774%num))) ((@Eref VarOrder.T (32773%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32768) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32773)).
 have Guard32743:=G.excludes_row R.row_32743 view ltac:(unfold R.all_rows;do 91 right;left;reflexivity) Logic.eq_refl Active.
 have Clear26833:=Old.skip view 26833%num 32743%num ((@Eref VarOrder.T (32749%num))) ((@Eref VarOrder.T (32748%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32743) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear32748)).
 have Guard26832:=G.excludes_row R.row_26832 view ltac:(unfold R.all_rows;do 57 right;left;reflexivity) Logic.eq_refl Active.
 have Clear26819:=Old.skip view 26819%num 26832%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26833%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26832) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26833)).
 have Guard26816:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.disabled_false view.
 have Clear26806:=Old.skip view 26806%num 26816%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26819%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26816) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26819)).
 have Guard26805:=G.excludes_row R.row_26805 view ltac:(unfold R.all_rows;do 56 right;left;reflexivity) Logic.eq_refl Active.
 have Clear26793:=Old.skip view 26793%num 26805%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26806%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26805) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26806)).
 have Guard26790:=G.excludes_row R.row_26790 view ltac:(unfold R.all_rows;do 55 right;left;reflexivity) Logic.eq_refl Active.
 have Clear26737:=Old.skip view 26737%num 26790%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26793%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26790) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26793)).
 have Guard26736:=G.excludes_row R.row_26736 view ltac:(unfold R.all_rows;do 54 right;left;reflexivity) Logic.eq_refl Active.
 have Clear26683:=Old.skip view 26683%num 26736%num ((@Eref VarOrder.T (26738%num))) ((@Eref VarOrder.T (26737%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26736) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26737)).
 have Guard26682:=G.excludes_row R.row_26682 view ltac:(unfold R.all_rows;do 53 right;left;reflexivity) Logic.eq_refl Active.
 have Clear21071:=Old.skip view 21071%num 26682%num ((@Eref VarOrder.T (26684%num))) ((@Eref VarOrder.T (26683%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26682) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear26683)).
 have Guard21070:=G.excludes_row R.row_21070 view ltac:(unfold R.all_rows;do 19 right;left;reflexivity) Logic.eq_refl Active.
 have Clear20871:=Old.skip view 20871%num 21070%num ((@Eref VarOrder.T (21072%num))) ((@Eref VarOrder.T (21071%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard21070) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear21071)).
 have Guard20870:=G.excludes_row R.row_20870 view ltac:(unfold R.all_rows;do 18 right;left;reflexivity) Logic.eq_refl Active.
 have Clear15249:=Old.skip view 15249%num 20870%num ((@Eref VarOrder.T (20872%num))) ((@Eref VarOrder.T (20871%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard20870) ltac:(rewrite ?P.value_ref ?P.value_literal;exact (Clear20871)).
 exact Clear15249.
Qed.
End Actual.
Print Assumptions selected_setpc_clear.
End ReferenceAUIPCSetPC.
