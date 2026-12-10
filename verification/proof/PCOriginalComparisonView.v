From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require PCOriginalComparisonBindings PCObservedCanonicalNecessity UIntNodeEquality ReferenceArchitecturalPCStep.
Module PCOriginalComparisonView.
Module B:=PCOriginalComparisonBindings.PCOriginalComparisonBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Ref:=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.
Module W:=IMWeakPCFrontier.IMWeakPCFrontier.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.statement_pending;cbn[B.statements List.In];tauto.
Ltac field:=apply B.field_type;cbn[B.typed_fields List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma reference_alias:Store.acc 9020%num(A.lane_store view)=Store.acc 14718%num(A.lane_store view).
Proof.
 have Alias:=A.lane_reference_connection view 9020%num 9699%num 64 ltac:(member)ltac:(field).
 by rewrite Alias Ref.actual_pc P.fit_uint_low.
Qed.
Lemma widths:
 size(Store.acc 8601%num(A.lane_store view))=64 /\size(Store.acc 9020%num(A.lane_store view))=64.
Proof.
 have DUT:=A.lane_reference_connection view 8601%num 8386%num 64 ltac:(member)ltac:(field).
 have RefWire:=A.lane_reference_connection view 9020%num 9699%num 64 ltac:(member)ltac:(field).
 by rewrite DUT RefWire !P.fit_uint_low !size_low.
Qed.
Lemma comparison_equation:
 Store.acc 8706%num(A.lane_store view)=[::Store.acc 8601%num(A.lane_store view)==Store.acc 9020%num(A.lane_store view)].
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ 8706%num _ (V.view_nodes view 8706%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 8601%num)(@Eref VarOrder.T 9020%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary !P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(B.field_type view 8601%num(Fuint 64)ltac:(cbn[B.typed_fields List.In];tauto))(B.field_type view 9020%num(Fuint 64)ltac:(cbn[B.typed_fields List.In];tauto))in Value.
 have[DW RW]:=widths.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]in Value. rewrite ?zext0 ?DW ?RW in Value. cbn in Value. rewrite !zext0 in Value. exact Value.
Qed.
Lemma comparison_values:
 is_zero(Store.acc 8706%num(A.lane_store view))=false ->
 Store.acc 8601%num(A.lane_store view)=Store.acc 14718%num(A.lane_store view).
Proof.
 rewrite comparison_equation. case Same:(Store.acc 8601%num(A.lane_store view)==Store.acc 9020%num(A.lane_store view));last discriminate.
 move=>_. rewrite -reference_alias. exact(eqP Same).
Qed.

End Actual.
Theorem original_predicate_requires_canonical choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8706%num(A.lane_store after))=false ->W.canonical39(Store.acc 14718%num(A.lane_store after)).
Proof.
 move=>Predicate. apply(PCObservedCanonicalNecessity.PCObservedCanonicalNecessity.comparison_requires_canonical choices p0 p1 older i0 s0 i1 s1 before after).
 exact(f_equal(low 64)(comparison_values after Predicate)).
Qed.
Theorem actual_predicate_iff_canonical choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)tokens owner:
 W.low_frontier before tokens ->T.wb_token tokens=Some owner ->
 (is_zero(Store.acc 8706%num(A.lane_store after))=false <->W.canonical39(Store.acc 14718%num(A.lane_store after))).
Proof.
 move=>Frontier Slot. split;first exact(original_predicate_requires_canonical choices p0 p1 older i0 s0 i1 s1 before after).
 move=>Canonical. have Same:=proj2(W.observed_match_iff_canonical choices p0 p1 older i0 s0 i1 s1 before after tokens owner Frontier Slot)Canonical.
 have[DW RW]:=widths after.
 rewrite -(reference_alias after)in Same.
 have DL:=low_size(Store.acc 8601%num(A.lane_store after)).
 have RL:=low_size(Store.acc 9020%num(A.lane_store after)).
 rewrite DW in DL. rewrite RW in RL.
 have Equal:Store.acc 8601%num(A.lane_store after)=Store.acc 9020%num(A.lane_store after).
 { by rewrite DL RL in Same. }
 by rewrite comparison_equation Equal eqxx.
Qed.
Print Assumptions original_predicate_requires_canonical.
Print Assumptions actual_predicate_iff_canonical.
End PCOriginalComparisonView.
