From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryCacheSpacingBindings DUTMemoryCacheTransition BooleanNodeZero BooleanNodeInactive ParameterizedRFTransitionCone DUTLSExecMisaligned.
Module DUTMemoryCacheSpacing.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.member_pending;cbn[DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.statements List.In];tauto.
Ltac typ:=apply DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.wire_type;cbn[DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.wires List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma guard_3490 word : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->size word=3 ->
 Store.acc 3490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::word==[::false;false;false]].
Proof.
 move=> Word Size. have Typ:TE.vtyp 3436%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3490%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 3)[::false;false;false])(@Eref VarOrder.T 3436%num))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ Word in Value.
 destruct word as[|a word];try discriminate Size. destruct word as[|b word];try discriminate Size. destruct word as[|c tail];try discriminate Size. destruct tail;try discriminate Size.
 destruct a,b,c;exact Value.
Qed.
Lemma guard_3494 word : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->size word=3 ->
 Store.acc 3494%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::word==[::true;false;false]].
Proof.
 move=> Word Size. have Typ:TE.vtyp 3436%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3494%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 3)[::true;false;false])(@Eref VarOrder.T 3436%num))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ Word in Value.
 destruct word as[|a word];try discriminate Size. destruct word as[|b word];try discriminate Size. destruct word as[|c tail];try discriminate Size. destruct tail;try discriminate Size.
 destruct a,b,c;exact Value.
Qed.
Lemma guard_3497 word : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->size word=3 ->
 Store.acc 3497%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::word==[::false;true;false]].
Proof.
 move=> Word Size. have Typ:TE.vtyp 3436%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3497%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 3)[::false;true;false])(@Eref VarOrder.T 3436%num))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ Word in Value.
 destruct word as[|a word];try discriminate Size. destruct word as[|b word];try discriminate Size. destruct word as[|c tail];try discriminate Size. destruct tail;try discriminate Size.
 destruct a,b,c;exact Value.
Qed.
Lemma guard_3500 word : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->size word=3 ->
 Store.acc 3500%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::word==[::true;true;false]].
Proof.
 move=> Word Size. have Typ:TE.vtyp 3436%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3500%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 3)[::true;true;false])(@Eref VarOrder.T 3436%num))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ Word in Value.
 destruct word as[|a word];try discriminate Size. destruct word as[|b word];try discriminate Size. destruct word as[|c tail];try discriminate Size. destruct tail;try discriminate Size.
 destruct a,b,c;exact Value.
Qed.
Lemma guard_3503 word : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->size word=3 ->
 Store.acc 3503%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::word==[::false;false;true]].
Proof.
 move=> Word Size. have Typ:TE.vtyp 3436%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3503%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 3)[::false;false;true])(@Eref VarOrder.T 3436%num))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ Word in Value.
 destruct word as[|a word];try discriminate Size. destruct word as[|b word];try discriminate Size. destruct word as[|c tail];try discriminate Size. destruct tail;try discriminate Size.
 destruct a,b,c;exact Value.
Qed.
Lemma guard_3505 word : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->size word=3 ->
 Store.acc 3505%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::word==[::true;false;true]].
Proof.
 move=> Word Size. have Typ:TE.vtyp 3436%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3505%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 3)[::true;false;true])(@Eref VarOrder.T 3436%num))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ Word in Value.
 destruct word as[|a word];try discriminate Size. destruct word as[|b word];try discriminate Size. destruct word as[|c tail];try discriminate Size. destruct tail;try discriminate Size.
 destruct a,b,c;exact Value.
Qed.
Theorem mode_0_next : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 List.In (Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::from_nat 3 0;from_nat 3 1;from_nat 3 3].
Proof.
 move=> Word. have Size:size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 by rewrite Word.
 have Next:=DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_state view Size.
 have G3490:=guard_3490 _ Word erefl.
 have G3494:=guard_3494 _ Word erefl.
 have G3497:=guard_3497 _ Word erefl.
 have G3500:=guard_3500 _ Word erefl.
 have G3503:=guard_3503 _ Word erefl.
 have G3505:=guard_3505 _ Word erefl.
 unfold DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3435,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3488,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3489,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3492,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3493,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3495,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3496,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3498,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3499,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3501,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3502,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3504,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3514,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3436 in Next.
 rewrite G3490 G3494 G3497 G3500 G3503 G3505 Word in Next.
 rewrite Next. cbn. repeat match goal with |-context[is_zero ?x]=>case:(is_zero x) end;cbn;tauto.
Qed.
Theorem mode_1_next : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;false;false] ->
 List.In (Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::from_nat 3 0;from_nat 3 1;from_nat 3 2].
Proof.
 move=> Word. have Size:size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 by rewrite Word.
 have Next:=DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_state view Size.
 have G3490:=guard_3490 _ Word erefl.
 have G3494:=guard_3494 _ Word erefl.
 have G3497:=guard_3497 _ Word erefl.
 have G3500:=guard_3500 _ Word erefl.
 have G3503:=guard_3503 _ Word erefl.
 have G3505:=guard_3505 _ Word erefl.
 unfold DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3435,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3488,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3489,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3492,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3493,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3495,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3496,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3498,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3499,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3501,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3502,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3504,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3514,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3436 in Next.
 rewrite G3490 G3494 G3497 G3500 G3503 G3505 Word in Next.
 rewrite Next. cbn. repeat match goal with |-context[is_zero ?x]=>case:(is_zero x) end;cbn;tauto.
Qed.
Theorem mode_2_next : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;true;false] ->
 List.In (Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::from_nat 3 0;from_nat 3 2;from_nat 3 5].
Proof.
 move=> Word. have Size:size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 by rewrite Word.
 have Next:=DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_state view Size.
 have G3490:=guard_3490 _ Word erefl.
 have G3494:=guard_3494 _ Word erefl.
 have G3497:=guard_3497 _ Word erefl.
 have G3500:=guard_3500 _ Word erefl.
 have G3503:=guard_3503 _ Word erefl.
 have G3505:=guard_3505 _ Word erefl.
 unfold DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3435,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3488,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3489,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3492,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3493,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3495,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3496,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3498,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3499,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3501,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3502,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3504,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3514,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3436 in Next.
 rewrite G3490 G3494 G3497 G3500 G3503 G3505 Word in Next.
 rewrite Next. cbn. repeat match goal with |-context[is_zero ?x]=>case:(is_zero x) end;cbn;tauto.
Qed.
Theorem mode_3_next : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;true;false] ->
 List.In (Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::from_nat 3 0;from_nat 3 3;from_nat 3 4].
Proof.
 move=> Word. have Size:size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 by rewrite Word.
 have Next:=DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_state view Size.
 have G3490:=guard_3490 _ Word erefl.
 have G3494:=guard_3494 _ Word erefl.
 have G3497:=guard_3497 _ Word erefl.
 have G3500:=guard_3500 _ Word erefl.
 have G3503:=guard_3503 _ Word erefl.
 have G3505:=guard_3505 _ Word erefl.
 unfold DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3435,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3488,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3489,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3492,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3493,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3495,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3496,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3498,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3499,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3501,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3502,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3504,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3514,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3436 in Next.
 rewrite G3490 G3494 G3497 G3500 G3503 G3505 Word in Next.
 rewrite Next. cbn. repeat match goal with |-context[is_zero ?x]=>case:(is_zero x) end;cbn;tauto.
Qed.
Theorem mode_4_next : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;true] ->
 List.In (Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::from_nat 3 0;from_nat 3 4;from_nat 3 5].
Proof.
 move=> Word. have Size:size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 by rewrite Word.
 have Next:=DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_state view Size.
 have G3490:=guard_3490 _ Word erefl.
 have G3494:=guard_3494 _ Word erefl.
 have G3497:=guard_3497 _ Word erefl.
 have G3500:=guard_3500 _ Word erefl.
 have G3503:=guard_3503 _ Word erefl.
 have G3505:=guard_3505 _ Word erefl.
 unfold DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3435,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3488,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3489,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3492,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3493,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3495,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3496,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3498,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3499,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3501,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3502,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3504,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3514,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3436 in Next.
 rewrite G3490 G3494 G3497 G3500 G3503 G3505 Word in Next.
 rewrite Next. cbn. repeat match goal with |-context[is_zero ?x]=>case:(is_zero x) end;cbn;tauto.
Qed.
Theorem mode_5_next : Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;false;true] ->
 List.In (Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::from_nat 3 0;from_nat 3 5].
Proof.
 move=> Word. have Size:size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 by rewrite Word.
 have Next:=DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_state view Size.
 have G3490:=guard_3490 _ Word erefl.
 have G3494:=guard_3494 _ Word erefl.
 have G3497:=guard_3497 _ Word erefl.
 have G3500:=guard_3500 _ Word erefl.
 have G3503:=guard_3503 _ Word erefl.
 have G3505:=guard_3505 _ Word erefl.
 unfold DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3435,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3488,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3489,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3492,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3493,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3495,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3496,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3498,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3499,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3501,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3502,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3504,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3514,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3436 in Next.
 rewrite G3490 G3494 G3497 G3500 G3503 G3505 Word in Next.
 rewrite Next. cbn. repeat match goal with |-context[is_zero ?x]=>case:(is_zero x) end;cbn;tauto.
Qed.
End Actual.
Print Assumptions mode_0_next.
Print Assumptions mode_1_next.
Print Assumptions mode_2_next.
Print Assumptions mode_3_next.
Print Assumptions mode_4_next.
Print Assumptions mode_5_next.
End DUTMemoryCacheSpacing.
