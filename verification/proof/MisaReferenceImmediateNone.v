From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MisaReferenceCSRGuardValues MisaReferenceLegalityGates MisaReferencePresenceGates MisaReferenceNonzeroBindings MisaImmediateAddressBindings MisaReferenceActualChoice MisaSelectedImmediateControl CSRReferenceDestination CSRMscratchAccessFormulas ReferenceMscratchReadTypes MscratchWDataReferenceMath ParameterizedRFTransitionCone.
Module MisaReferenceImmediateNone.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module G:=MisaReferenceCSRGuardValues.MisaReferenceCSRGuardValues.
Module L:=MisaReferenceLegalityGates.MisaReferenceLegalityGates.
Module H:=MisaReferencePresenceGates.MisaReferencePresenceGates.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma nonzero_gate {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)id:
 List.In id[::16383%num;15453%num] ->
 Store.acc id(A.lane_store view)=[::~~is_zero(Store.acc 21679%num(A.lane_store view))].
Proof.
 move=>Member.
 have Pending:List.In(@Snode VarOrder.T id(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 21679%num)(@Econst VarOrder.T(Fuint 1)[::false])))(C.pending lo_module_0_stmts).
 { destruct Member as[Same|[Same|Impossible]];try contradiction;subst id.
   - apply MisaReferenceNonzeroBindings.MisaReferenceNonzeroBindings.pending. unfold MisaReferenceNonzeroBindings.MisaReferenceNonzeroBindings.statements. left;reflexivity.
   - apply MisaReferenceNonzeroBindings.MisaReferenceNonzeroBindings.pending. unfold MisaReferenceNonzeroBindings.MisaReferenceNonzeroBindings.statements. right;left;reflexivity. }
 have[_ Saved]:=P.node_legacy choices phase[::]_ _ id _ (V.view_nodes view id _ Pending)Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary P.value_ref P.value_literal in Saved.
 cbn[LoFirrtl.type_of_fexpr]in Saved.
 have Typ:=MscratchWDataReferenceMath.MscratchWDataReferenceMath.type_21679 view.
 rewrite Typ in Saved.
 change(Store.acc id(A.lane_store view)=C.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(Store.acc 21679%num(A.lane_store view))[::false]))in Saved.
 rewrite(CSRMscratchAccessFormulas.CSRMscratchAccessFormulas.neq_zero5 _(MscratchWDataReferenceMath.MscratchWDataReferenceMath.width_21679 view))in Saved.
 rewrite(P.fit_at_width 1 [::~~is_zero(Store.acc 21679%num(A.lane_store view))]ltac:(reflexivity))in Saved.
 exact Saved.
Qed.
Lemma address_gate {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)id:
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 ->List.In id[::16857%num;15928%num] ->
 Store.acc id(A.lane_store view)=[::true].
Proof.
 move=>Address Member.
 have Pending:List.In(@Snode VarOrder.T id(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 15513%num)(@Econst VarOrder.T(Fuint 12)[::true;false;false;false;false;false;false;false;true;true;false;false])))(C.pending lo_module_0_stmts).
 { destruct Member as[Same|[Same|Impossible]];try contradiction;subst id.
   - apply MisaImmediateAddressBindings.MisaImmediateAddressBindings.pending. unfold MisaImmediateAddressBindings.MisaImmediateAddressBindings.statements. left;reflexivity.
   - apply MisaImmediateAddressBindings.MisaImmediateAddressBindings.pending. unfold MisaImmediateAddressBindings.MisaImmediateAddressBindings.statements. right;left;reflexivity. }
 have[_ Saved]:=P.node_legacy choices phase[::]_ _ id _ (V.view_nodes view id _ Pending)Logic.eq_refl.
 have Typ:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view 15513%num ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity).
 have Width:size(Store.acc 15513%num(A.lane_store view)) = 12 by rewrite Address size_from_nat.
 rewrite(MisaSelectedImmediateControl.MisaSelectedImmediateControl.reference_literal_comparison 15513%num 12 [::true;false;false;false;false;false;false;false;true;true;false;false](from_nat 12 769)(A.lane_store view)(V.view_types view)Typ Width ltac:(reflexivity)ltac:(vm_compute;reflexivity))Address in Saved.
 exact Saved.
Qed.
Theorem actual_choice_6 {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern 6(Store.acc 14936%num(A.lane_store view)) ->
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 ->
 S.choice_10205(A.lane_store view)=
 (if is_zero(Store.acc 21679%num(A.lane_store view))then None else Some S.RSI).
Proof.
 move=>Pattern Address.
 have Class:List.In 6 D.operations by cbn[D.operations List.In];tauto.
 have[Valid _]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction view 6 Class Pattern.
 have G1:=G.guard_1 view 6 Class Pattern.
 have G2:=G.guard_2 view 6 Class Pattern.
 have G3:=G.guard_3 view 6 Class Pattern.
 have G5:=G.guard_5 view 6 Class Pattern.
 have G6:=G.guard_6 view 6 Class Pattern.
 have G7:=G.guard_7 view 6 Class Pattern.
 have Read:=L.actual_read_gate view 16325%num Address ltac:(unfold L.targets;do 4 right;left;reflexivity).
 have Present:=H.actual_presence view 16409%num Address ltac:(unfold MisaReferencePresenceBindings.MisaReferencePresenceBindings.targets;do 4 right;left;reflexivity).
 have Addr:=address_gate view 16857%num Address ltac:(left;reflexivity).
 have Nonzero:=nonzero_gate view 16383%num ltac:(left;reflexivity).
 rewrite /S.choice_10205 /S.choice_14580 Valid.
 rewrite /S.choice_14663 G7 /= /S.choice_15323 G6 /= /S.choice_16255 Read /= /S.choice_16349 Nonzero.
 case Zero:(is_zero(Store.acc 21679%num(A.lane_store view))).
 - by rewrite /S.choice_16254 G5 /= /S.choice_17180 G3 /= /S.choice_18113 G2 /= /S.choice_19039 G1 /=.
 - by rewrite /S.choice_16407 Present /= /S.choice_16433 Addr /=.
Qed.
Theorem actual_choice_7 {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern 7(Store.acc 14936%num(A.lane_store view)) ->
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 ->
 S.choice_10205(A.lane_store view)=
 (if is_zero(Store.acc 21679%num(A.lane_store view))then None else Some S.RCI).
Proof.
 move=>Pattern Address.
 have Class:List.In 7 D.operations by cbn[D.operations List.In];tauto.
 have[Valid _]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction view 7 Class Pattern.
 have G1:=G.guard_1 view 7 Class Pattern.
 have G2:=G.guard_2 view 7 Class Pattern.
 have G3:=G.guard_3 view 7 Class Pattern.
 have G5:=G.guard_5 view 7 Class Pattern.
 have G6:=G.guard_6 view 7 Class Pattern.
 have G7:=G.guard_7 view 7 Class Pattern.
 have Read:=L.actual_read_gate view 15395%num Address ltac:(unfold L.targets;do 5 right;left;reflexivity).
 have Present:=H.actual_presence view 15479%num Address ltac:(unfold MisaReferencePresenceBindings.MisaReferencePresenceBindings.targets;do 5 right;left;reflexivity).
 have Addr:=address_gate view 15928%num Address ltac:(right;left;reflexivity).
 have Nonzero:=nonzero_gate view 15453%num ltac:(right;left;reflexivity).
 rewrite /S.choice_10205 /S.choice_14580 Valid.
 rewrite /S.choice_14663 G7 /= /S.choice_15324 Read /= /S.choice_15419 Nonzero.
 case Zero:(is_zero(Store.acc 21679%num(A.lane_store view))).
 - rewrite /S.choice_15323 G6 /=.
   by rewrite /S.choice_16254 G5 /= /S.choice_17180 G3 /= /S.choice_18113 G2 /= /S.choice_19039 G1 /=.
 - by rewrite /S.choice_15477 Present /= /S.choice_15503 Addr /=.
Qed.
Theorem none_iff_zero {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)op:
 List.In op[::6;7] ->D.pattern op(Store.acc 14936%num(A.lane_store view)) ->
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 ->
 (S.choice_10205(A.lane_store view)=None <->is_zero(Store.acc 21679%num(A.lane_store view))=true).
Proof.
 move=>Class Pattern Address.
 destruct Class as[Same|[Same|Impossible]];try contradiction;subst op.
 - rewrite(actual_choice_6 view Pattern Address). by case:(is_zero(Store.acc 21679%num(A.lane_store view)));split;move=>H;try reflexivity;discriminate H.
 - rewrite(actual_choice_7 view Pattern Address). by case:(is_zero(Store.acc 21679%num(A.lane_store view)));split;move=>H;try reflexivity;discriminate H.
Qed.
Print Assumptions actual_choice_6.
Print Assumptions actual_choice_7.
Print Assumptions none_iff_zero.
End MisaReferenceImmediateNone.
