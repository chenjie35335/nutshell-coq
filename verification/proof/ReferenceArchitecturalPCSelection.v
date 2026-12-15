From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceArchitecturalPCBindings ReferenceArchitecturalPCStep ReferenceArchitecturalPCNextTypes ReferenceComparisonArithmetic RFWriteCone.
Module ReferenceArchitecturalPCSelection.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env Store.acc TE.vtyp.
Ltac pending:=apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statement_pending;cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statements List.In];tauto.
Theorem actual_selection {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 14581%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 66)
 (if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zext 2(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else Store.acc 14719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have TW:TE.vtyp 9700%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.field_type. cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.typed_fields List.In];tauto. }
 have Alias:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14718%num(@Eref VarOrder.T 9700%num)ltac:(pending).
 have[TP _]:=ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)14718%num 9700%num Alias TW.
 have TC:=NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.actual_type view.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14581%num(@Emux VarOrder.T(@Eref VarOrder.T 9772%num)(@Eref VarOrder.T 14719%num)(@Eref VarOrder.T 14718%num))ltac:(pending).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)14581%num _ Node(erefl true).
 rewrite RFWriteCone.RFWriteCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TC TP !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite !zext0 in Value.
 case E:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value |- *;exact Value.
Qed.
Lemma padded_pc_low {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 64(zext 2(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Width:size(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite NutProof.ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.actual_pc size_low.
 by rewrite -{1}Width low_zext.
Qed.
Theorem actual_pc_step choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then
 (if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else low 64(Store.acc 14719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))
 else NutProof.ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 rewrite(NutProof.ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.actual_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after)(actual_selection before)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (erefl true:64<=66)).
 case:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));last reflexivity.
 case:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));[exact(padded_pc_low before)|reflexivity].
Qed.
Theorem no_instruction_hold choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before).
Proof. move=>Reset Idle. by rewrite(actual_pc_step choices p0 p1 older i0 s0 i1 s1 before after)Reset Idle. Qed.
Print Assumptions actual_selection.
Print Assumptions actual_pc_step.
Print Assumptions no_instruction_hold.
End ReferenceArchitecturalPCSelection.
