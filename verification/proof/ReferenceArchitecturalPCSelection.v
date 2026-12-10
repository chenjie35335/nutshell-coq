From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceArchitecturalPCBindings ReferenceArchitecturalPCStep ReferenceArchitecturalPCNextTypes ReferenceComparisonArithmetic RFWriteCone.
Module ReferenceArchitecturalPCSelection.
Module B:=ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.
Module S:=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.
Module T:=ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env Store.acc TE.vtyp.
Ltac pending:=apply B.statement_pending;cbn[B.statements List.In];tauto.
Theorem actual_selection {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 14581%num(L.lane_store view)=C.fit(Fuint 66)
 (if is_zero(Store.acc 9772%num(L.lane_store view))then zext 2(Store.acc 14718%num(L.lane_store view))else Store.acc 14719%num(L.lane_store view)).
Proof.
 have TW:TE.vtyp 9700%num(V.view_types view)=Fuint 64.
 { apply B.field_type. cbn[B.typed_fields List.In];tauto. }
 have Alias:=V.view_nodes view 14718%num(@Eref VarOrder.T 9700%num)ltac:(pending).
 have[TP _]:=ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](V.view_types view)(L.lane_store view)14718%num 9700%num Alias TW.
 have TC:=T.actual_type view.
 have Node:=V.view_nodes view 14581%num(@Emux VarOrder.T(@Eref VarOrder.T 9772%num)(@Eref VarOrder.T 14719%num)(@Eref VarOrder.T 14718%num))ltac:(pending).
 have[_ Value]:=P.node_legacy choices phase[::](V.view_types view)(L.lane_store view)14581%num _ Node(erefl true).
 rewrite RFWriteCone.RFWriteCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TC TP !P.value_ref in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite !zext0 in Value.
 case E:(is_zero(Store.acc 9772%num(L.lane_store view)))in Value |- *;exact Value.
Qed.
Lemma padded_pc_low {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 low 64(zext 2(Store.acc 14718%num(L.lane_store view)))=Store.acc 14718%num(L.lane_store view).
Proof.
 have Width:size(Store.acc 14718%num(L.lane_store view))=64 by rewrite S.actual_pc size_low.
 by rewrite -{1}Width low_zext.
Qed.
Theorem actual_pc_step choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 14718%num(L.lane_store after)=
 if is_zero(Store.acc 8902%num(L.lane_store before))then
 (if is_zero(Store.acc 9772%num(L.lane_store before))then Store.acc 14718%num(L.lane_store before)else low 64(Store.acc 14719%num(L.lane_store before)))
 else S.reset_pc.
Proof.
 rewrite(S.actual_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after)(actual_selection before)P.fit_uint_low (low_low _ (erefl true:64<=66)).
 case:(is_zero(Store.acc 8902%num(L.lane_store before)));last reflexivity.
 case:(is_zero(Store.acc 9772%num(L.lane_store before)));[exact(padded_pc_low before)|reflexivity].
Qed.
Theorem no_instruction_hold choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8902%num(L.lane_store before))=true ->
 is_zero(Store.acc 9772%num(L.lane_store before))=true ->
 Store.acc 14718%num(L.lane_store after)=Store.acc 14718%num(L.lane_store before).
Proof. move=>Reset Idle. by rewrite(actual_pc_step choices p0 p1 older i0 s0 i1 s1 before after)Reset Idle. Qed.
Print Assumptions actual_selection.
Print Assumptions actual_pc_step.
Print Assumptions no_instruction_hold.
End ReferenceArchitecturalPCSelection.
