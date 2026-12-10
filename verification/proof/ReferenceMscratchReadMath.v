From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualSelectedNodeEquations ActualFlatEdgeView ReferenceMscratchReadBindings ReferenceMscratchReadTypes ReferenceMscratchBranches ReferenceMscratchTypes UIntLiteralComparison ParameterizedRFTransitionCone LoExpressionFacts.
From NutProof Require ReferenceMscratchReadSelection.
Module ReferenceMscratchReadMath.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma source_nodes : all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements=true.
Proof. vm_compute. reflexivity. Qed.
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
Definition read_value xlen old := if xlen==from_nat 8 32 then zext 32 (low 32 old)
 else if xlen==from_nat 8 64 then old else zeros 64.
Theorem actual_csrrci_read {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (15513%num) (C.current_values (V.view_state view))=from_nat 12 832 ->
 Store.acc (21956%num) (C.current_values (V.view_state view))=
 read_value (Store.acc (14551%num) (C.current_values (V.view_state view)))
 (Store.acc (14660%num) (C.current_values (V.view_state view))).
Proof.
 move=>Address.
 exact(ReferenceMscratchReadSelection.ReferenceMscratchReadSelection.value_21956 view Address).
Qed.
Print Assumptions actual_csrrci_read.
End ReferenceMscratchReadMath.
