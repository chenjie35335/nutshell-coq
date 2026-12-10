From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryCacheSpacingBindings DUTMemoryCacheTransition BooleanNodeZero BooleanNodeInactive ParameterizedRFTransitionCone DUTLSExecMisaligned DUTMemoryCacheSpacing.
Module DUTMemoryCacheConsumeIdle.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.member_pending;cbn[DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.statements List.In];tauto.
Ltac typ:=apply DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.wire_type;cbn[DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.wires List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma response_guard word :Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->size word=3 ->
 Store.acc 3482%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::word==[::true;false;true]].
Proof.
 move=> Word Size. have Typ:TE.vtyp 3436%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3482%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 3436%num)(@Econst VarOrder.T(Fuint 3)[::true;false;true]))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ Word in Value.
 destruct word as[|a word];try discriminate Size. destruct word as[|b word];try discriminate Size. destruct word as[|c tail];try discriminate Size. destruct tail;try discriminate Size.
 destruct a,b,c;exact Value.
Qed.
Theorem response_mode5 :size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 ->
 is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;false;true].
Proof.
 move=> Size Active. have Guard:=response_guard _ erefl Size.
 case Equal:(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==[::true;false;true]);first by move/eqP:Equal.
 rewrite Equal in Guard.
 have NF:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3481%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 3432%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have TF:=proj1 NF. cbn[LoFirrtl.type_of_fexpr]in TF.
 have NW:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3482%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 3436%num)(@Econst VarOrder.T(Fuint 3)[::true;false;true]))ltac:(member).
 have TW:=proj1 NW. cbn[LoFirrtl.type_of_fexpr]in TW.
 have NA:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3442%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3482%num)(@Eref VarOrder.T 3481%num))ltac:(member).
 have Gate:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3442%num 3482%num 3481%num TW TF(or_introl Guard)NA.
 have Connection:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 211%num 3442%num 1 ltac:(member)ltac:(typ).
 rewrite Connection Gate in Active. discriminate Active.
Qed.
Theorem consumed_idle :size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 ->
 Store.acc 3519%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false;false].
Proof.
 move=> Size Fire.
 have TR:TE.vtyp 46%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have TV:TE.vtyp 211%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have NFire:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3519%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 46%num)(@Eref VarOrder.T 211%num))ltac:(member).
 have Active:is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have [_ Disabled]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ NFire erefl.
   rewrite value_binary in Disabled. cbn[LoFirrtl.type_of_fexpr]in Disabled.
   rewrite TR TV !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Disabled.
   cbn[LoFirrtl.ebinop_op]in Disabled. rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Disabled.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB in Disabled.
   have Head:low 1(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false].
   { destruct(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|b rest];first reflexivity.
     rewrite is_zero_cons in Zero. move/andP:Zero=>[/eqP Same _]. subst b. by rewrite low_cons low0. }
   rewrite Head Fire in Disabled.
   destruct(Store.acc 46%num(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|b rest]; rewrite ?low_cons ?low_nil ?low0 ?andB_cons ?andbF in Disabled;cbn in Disabled;discriminate Disabled. }
 have Word:=response_mode5 Size Active.
 have NCopy:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3508%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 46%num)(@Eref VarOrder.T 211%num))ltac:(member).
 have [_ VF]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ NFire erefl.
 have [TC VC]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ NCopy erefl.
 have Copy:Store.acc 3508%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite VC -VF Fire.
 have T3508:=proj1 NCopy. cbn[LoFirrtl.type_of_fexpr]in T3508. rewrite TR TV in T3508.
 have T3432:TE.vtyp 3432%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have NOr1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3507%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 3508%num)(@Eref VarOrder.T 3432%num))ltac:(member).
 have One:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3507%num 3508%num 3432%num T3508 T3432(or_introl Copy)NOr1.
 have T3507:=proj1 NOr1. cbn[LoFirrtl.type_of_fexpr]in T3507. rewrite T3508 T3432 in T3507.
 have T3430:TE.vtyp 3430%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have NOr2:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3506%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 3507%num)(@Eref VarOrder.T 3430%num))ltac:(member).
 have Leave:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3506%num 3507%num 3430%num T3507 T3430(or_introl One)NOr2.
 have Next:=DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_state view Size.
 have G3490:=DUTMemoryCacheSpacing.DUTMemoryCacheSpacing.guard_3490 view _ Word erefl.
 have G3494:=DUTMemoryCacheSpacing.DUTMemoryCacheSpacing.guard_3494 view _ Word erefl.
 have G3497:=DUTMemoryCacheSpacing.DUTMemoryCacheSpacing.guard_3497 view _ Word erefl.
 have G3500:=DUTMemoryCacheSpacing.DUTMemoryCacheSpacing.guard_3500 view _ Word erefl.
 have G3503:=DUTMemoryCacheSpacing.DUTMemoryCacheSpacing.guard_3503 view _ Word erefl.
 have G3505:=DUTMemoryCacheSpacing.DUTMemoryCacheSpacing.guard_3505 view _ Word erefl.
 unfold DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3435,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3488,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3489,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3492,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3493,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3495,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3496,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3498,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3499,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3501,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3502,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3504,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3514,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3436 in Next.
 rewrite G3490 G3494 G3497 G3500 G3503 G3505 Word Leave in Next.
 rewrite Next. cbn. by case:(is_zero(Store.acc 59%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
End Actual.
Print Assumptions response_mode5.
Print Assumptions consumed_idle.
End DUTMemoryCacheConsumeIdle.
