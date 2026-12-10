From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTQueueHeadBindings DUTQueueTailBindings ActualFlatEdgeView ActualRegisterLane RFWriteCone ParameterizedRFTransitionCone.
Module DUTQueuePointerRegisters.
Theorem next_head {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (313%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 ->
 Store.acc (314%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero (Store.acc (2%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))
 then LoCircuit.LoCircuit.fit (Fuint 2) (Store.acc (313%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) else [::false;false].
Proof.
 move=> SourceType.
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view (314%num) 2 (60%num)
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_prefix DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_suffix DUTQueueHeadBindings.DUTQueueHeadBindings.head_drive_prefix DUTQueueHeadBindings.DUTQueueHeadBindings.head_drive_suffix
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_driver_body DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_split DUTQueueHeadBindings.DUTQueueHeadBindings.head_drive_split DUTQueueHeadBindings.DUTQueueHeadBindings.head_reg_member
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_before DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_after DUTQueueHeadBindings.DUTQueueHeadBindings.head_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value DUTQueueHeadBindings.DUTQueueHeadBindings.head_driver_body choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (314%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 unfold DUTQueueHeadBindings.DUTQueueHeadBindings.head_driver_body in Value.
 rewrite RFWriteCone.RFWriteCone.value_mux in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite SourceType !RFWriteCone.RFWriteCone.value_ref ?Nat.max_id ?subnn ?zext0 in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?subnn ?zext0 in Value.
 case Zero: (is_zero (Store.acc (2%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Value |- *; cbn in Value.
 all: have Word:=Some_inj Value; rewrite -Word in Next; exact Next.
Qed.
Print Assumptions next_head.
Theorem next_tail {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (311%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 ->
 Store.acc (312%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero (Store.acc (2%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))
 then LoCircuit.LoCircuit.fit (Fuint 2) (Store.acc (311%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) else [::false;false].
Proof.
 move=> SourceType.
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view (312%num) 2 (60%num)
 DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_prefix DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_suffix DUTQueueTailBindings.DUTQueueTailBindings.tail_drive_prefix DUTQueueTailBindings.DUTQueueTailBindings.tail_drive_suffix
 DUTQueueTailBindings.DUTQueueTailBindings.tail_driver_body DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_split DUTQueueTailBindings.DUTQueueTailBindings.tail_drive_split DUTQueueTailBindings.DUTQueueTailBindings.tail_reg_member
 DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_before DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_after DUTQueueTailBindings.DUTQueueTailBindings.tail_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value DUTQueueTailBindings.DUTQueueTailBindings.tail_driver_body choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (312%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 unfold DUTQueueTailBindings.DUTQueueTailBindings.tail_driver_body in Value.
 rewrite RFWriteCone.RFWriteCone.value_mux in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite SourceType !RFWriteCone.RFWriteCone.value_ref ?Nat.max_id ?subnn ?zext0 in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?subnn ?zext0 in Value.
 case Zero: (is_zero (Store.acc (2%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Value |- *; cbn in Value.
 all: have Word:=Some_inj Value; rewrite -Word in Next; exact Next.
Qed.
Print Assumptions next_tail.
End DUTQueuePointerRegisters.
