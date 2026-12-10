From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchReadMath ActualSelectedNodeEquations ReferenceMisaReadExtraBindings ActualFlatEdgeView ReferenceMscratchReadBindings ReferenceMscratchReadTypes ReferenceMscratchBranches ReferenceMscratchTypes UIntLiteralComparison ParameterizedRFTransitionCone LoExpressionFacts.
Module ReferenceMisaReadHelpers.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env Store.acc TE.vtyp.
Lemma node_width choices phase path te store sink body width :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body ->
 TE.vtyp sink te=Fuint width -> size (Store.acc sink store)=width.
Proof. move=> [T [word [_ Saved]]] Typ. by rewrite Saved -T Typ P.fit_uint_low size_low. Qed.
Lemma zero_singleton b : is_zero [::b]=~~b.
Proof. by case:b. Qed.
Lemma fit_choice64 test left right : size left=64 -> size right=64 ->
 C.fit (Fuint 64) (if test then left else right)=if test then left else right.
Proof. move=> A B. case:test; apply P.fit_at_width; assumption. Qed.
Lemma extract63_0 word : extract 63 0 word=low 64 word.
Proof. unfold extract. change (high 64 (low 64 word)=low 64 word). rewrite -{1}(size_low 64 word). exact (high_size _). Qed.
Lemma extract31_0 word : extract 31 0 word=low 32 word.
Proof. unfold extract. change (high 32 (low 32 word)=low 32 word). rewrite -{1}(size_low 32 word). exact (high_size _). Qed.
Lemma and_value64 a b store te : TE.vtyp a te=Fuint 64 -> TE.vtyp b te=Fuint 64 ->
 C.value (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T a) (@Eref VarOrder.T b)) store te=andB (Store.acc a store) (Store.acc b store).
Proof. move=> A B. rewrite LoExpressionFacts.value_binary. cbn [L.type_of_fexpr]. rewrite A B !P.value_ref.
 change (andB (zext 0 (Store.acc a store)) (zext 0 (Store.acc b store))=andB (Store.acc a store) (Store.acc b store)). by rewrite !zext0. Qed.
Lemma and_value32_64 a b store te : TE.vtyp a te=Fuint 32 -> TE.vtyp b te=Fuint 64 ->
 C.value (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T a) (@Eref VarOrder.T b)) store te=andB (zext 32 (Store.acc a store)) (Store.acc b store).
Proof. move=> A B. rewrite LoExpressionFacts.value_binary. cbn [L.type_of_fexpr]. rewrite A B !P.value_ref.
 change (andB (zext 32 (Store.acc a store)) (zext 0 (Store.acc b store))=andB (zext 32 (Store.acc a store)) (Store.acc b store)). by rewrite zext0. Qed.
Lemma node_at {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) index sink body:
 List.nth_error ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements index=Some(@Snode VarOrder.T sink body) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)(C.current_values(V.view_state view))sink body.
Proof.
 move=>Found. apply List.nth_error_In in Found.
 exact(V.view_nodes view sink body(ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending _ Found)).
Qed.
Lemma extra_node_at {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) index sink body:
 List.nth_error ReferenceMisaReadExtraBindings.ReferenceMisaReadExtraBindings.statements index=Some(@Snode VarOrder.T sink body) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)(C.current_values(V.view_state view))sink body.
Proof.
 move=>Found. apply List.nth_error_In in Found.
 exact(V.view_nodes view sink body(ReferenceMisaReadExtraBindings.ReferenceMisaReadExtraBindings.pending _ Found)).
Qed.
Lemma typed1_at {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) index identifier:
 List.nth_error ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets1 index=Some identifier ->
 TE.vtyp identifier(V.view_types view)=Fuint 1.
Proof.
 move=>Found. apply List.nth_error_In in Found.
 exact(ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed1 view identifier Found).
Qed.
Lemma typed8_at {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) index identifier:
 List.nth_error ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets8 index=Some identifier ->
 TE.vtyp identifier(V.view_types view)=Fuint 8.
Proof.
 move=>Found. apply List.nth_error_In in Found.
 exact(ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed8 view identifier Found).
Qed.
Lemma typed12_at {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) index identifier:
 List.nth_error ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12 index=Some identifier ->
 TE.vtyp identifier(V.view_types view)=Fuint 12.
Proof.
 move=>Found. apply List.nth_error_In in Found.
 exact(ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view identifier Found).
Qed.
Lemma typed32_at {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) index identifier:
 List.nth_error ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets32 index=Some identifier ->
 TE.vtyp identifier(V.view_types view)=Fuint 32.
Proof.
 move=>Found. apply List.nth_error_In in Found.
 exact(ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed32 view identifier Found).
Qed.
Lemma typed64_at {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) index identifier:
 List.nth_error ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets64 index=Some identifier ->
 TE.vtyp identifier(V.view_types view)=Fuint 64.
Proof.
 move=>Found. apply List.nth_error_In in Found.
 exact(ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed64 view identifier Found).
Qed.
Print Assumptions node_at.
End ReferenceMisaReadHelpers.
