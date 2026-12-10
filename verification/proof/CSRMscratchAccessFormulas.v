From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CSRMscratchWriterLeafBindings CSRMscratchReferenceReadGates CSRMscratchDUTExceptionGate CSRReferenceDestination ReferenceBitwiseDestination ReferenceCSRGuardExclusion ReferenceCSRRowEffect CSRRegisterSourceKindDecode MscratchWritePrivilegeSignal ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module CSRMscratchAccessFormulas.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Lemma neq_zero5 word:size word=5 -> LoFirrtl.binop_bcmp Bneq word[::false]=[::~~is_zero word].
Proof.
 move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0.
 change([::~~(word==zeros 5)]=[::~~is_zero word]).
 have Zero:=is_zero_eq_zeros word. rewrite Width in Zero. by rewrite -Zero.
Qed.
Theorem actual_rd_flag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op id:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 List.In id[::20555%num;17765%num] ->
 Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~is_zero(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>Class Pattern Member.
 have Pending:List.In(@Snode VarOrder.T id(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 15936%num)(@Econst VarOrder.T(Fuint 1)[::false])))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { destruct Member as[Same|[Same|False]];try contradiction;subst id;apply CSRMscratchWriterLeafBindings.CSRMscratchWriterLeafBindings.pending;unfold CSRMscratchWriterLeafBindings.CSRMscratchWriterLeafBindings.statements.
   - do 2 right;left;reflexivity.
   - do 3 right;left;reflexivity. }
 have RDType:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.source_type view 15936%num(or_intror(or_intror(or_introl Logic.eq_refl))).
 have Width:size(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite(CSRReferenceDestination.CSRReferenceDestination.actual_field view op Class Pattern)size_extract.
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ id _ Eq Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite RDType in Value.
 change(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false]))in Value.
 rewrite(neq_zero5 _ Width)in Value.
 by destruct(is_zero(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Definition read_intent(op:nat)(store:Store.t):bool:=match op with 1|5=> ~~is_zero(Store.acc 15936%num store)|_=>true end.
Theorem actual_reference_enabled {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 15513%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 ReferenceCSRRowEffect.ReferenceCSRRowEffect.enabled op(ActualRegisterLane.ActualRegisterLane.lane_store view)=read_intent op(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Class Pattern Address.
 have Main:=ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true op view Class Pattern.
 have G0:=CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.actual_read_gate view 20013%num Address ltac:(unfold CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.targets;left;reflexivity).
 have G1:=CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.actual_read_gate view 19110%num Address ltac:(unfold CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.targets;do 1 right;left;reflexivity).
 have G2:=CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.actual_read_gate view 18184%num Address ltac:(unfold CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.targets;do 2 right;left;reflexivity).
 have G3:=CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.actual_read_gate view 17251%num Address ltac:(unfold CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.targets;do 3 right;left;reflexivity).
 have G4:=CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.actual_read_gate view 16325%num Address ltac:(unfold CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.targets;do 4 right;left;reflexivity).
 have G5:=CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.actual_read_gate view 15395%num Address ltac:(unfold CSRMscratchReferenceReadGates.CSRMscratchReferenceReadGates.targets;do 5 right;left;reflexivity).
 have R0:=actual_rd_flag view op 20555%num Class Pattern(or_introl Logic.eq_refl).
 have R1:=actual_rd_flag view op 17765%num Class Pattern(or_intror(or_introl Logic.eq_refl)).
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In]in Class.
 destruct Class as[Same|[Same|[Same|[Same|[Same|[Same|False]]]]]];try contradiction;subst op;
 cbn[ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard]in Main;
 unfold ReferenceCSRRowEffect.ReferenceCSRRowEffect.enabled,ReferenceCSRRowEffect.ReferenceCSRRowEffect.selected_row,read_intent;
 cbn[ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.row_flags all];
 by rewrite ?Main ?G0 ?G1 ?G2 ?G3 ?G4 ?G5 ?R0 ?R1 ?not_is_zero_singleton /= ?andbT.
Qed.
Theorem actual_privilege_compare {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 Store.acc 44028%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.ebinop_op(Bcomp Blt)(Fuint 2)(Fuint 2)(Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 3)).
Proof.
 move=>Address.
 have P0:List.In(@Snode VarOrder.T 44038%num(@Eprim_unop VarOrder.T(Uextr 9 8)(@Eref VarOrder.T 43683%num)))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply CSRMscratchWriterLeafBindings.CSRMscratchWriterLeafBindings.pending. unfold CSRMscratchWriterLeafBindings.CSRMscratchWriterLeafBindings.statements;left;reflexivity. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P0.
 have T0:=proj1 N0. change(TE.vtyp 44038%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2)in T0.
 have [_ V0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 44038%num _ N0 Logic.eq_refl.
 change(Store.acc 44038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(extract 9 8(Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in V0.
 rewrite Address in V0. change(Store.acc 44038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3)in V0.
 have P1:List.In(@Snode VarOrder.T 44028%num(@Eprim_binop VarOrder.T(Bcomp Blt)(@Eref VarOrder.T 41960%num)(@Eref VarOrder.T 44038%num)))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply CSRMscratchWriterLeafBindings.CSRMscratchWriterLeafBindings.pending. unfold CSRMscratchWriterLeafBindings.CSRMscratchWriterLeafBindings.statements;right;left;reflexivity. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P1.
 have [_ V1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 44028%num _ N1 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V1.
 cbn[LoFirrtl.type_of_fexpr]in V1. rewrite(MscratchWritePrivilegeSignal.MscratchWritePrivilegeSignal.mode_type view)T0 V0 in V1.
 exact V1.
Qed.
Theorem machine_access_privilege_clear {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 ->
 Store.acc 44028%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof. move=>Address Mode. rewrite(actual_privilege_compare view Address)Mode. reflexivity. Qed.
Print Assumptions actual_reference_enabled.
Print Assumptions actual_privilege_compare.
Print Assumptions machine_access_privilege_clear.
End CSRMscratchAccessFormulas.
