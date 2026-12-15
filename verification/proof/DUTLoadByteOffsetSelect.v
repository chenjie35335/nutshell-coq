From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone ImmediateExtensionSemantics.
From NutProof Require DUTLoadResultRouteBindings DUTLoadByteOffsetGuards DUTLoadByteOffsetSlices DUTLoadByteOffsetFoldTypes DUTLoadNarrowFormatSelect.
Module DUTLoadByteOffsetSelect.









Lemma promote_slice row word:
 firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(extract 63(8*NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code row)word)=NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.shifted row word.
Proof.
 have Width:size(extract 63(8*NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code row)word)=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width row by rewrite size_extract.
 rewrite(ImmediateExtensionSemantics.fit_is_zero_extend (NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width row)_ (NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width_bound row)Width).
 destruct row;reflexivity.
Qed.
Lemma fit_zero64:firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zeros 64)=zeros 64.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=apply NutProof.DUTLoadByteOffsetFoldTypes.DUTLoadByteOffsetFoldTypes.actual_type;unfold NutProof.DUTLoadByteOffsetFoldTypes.DUTLoadByteOffsetFoldTypes.targets;cbn[List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store sink expr.
Proof. move=>Member. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.member_pending _ Member)). Qed.
Lemma or_mixed sink left right n:
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)))NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements ->
 TE.vtyp left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->TE.vtyp right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint n ->
 size(Store.acc left store)=64 ->size(Store.acc right store)=n ->n<=64 ->
 Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(orB(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc left store))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc right store))).
Proof.
 move=>Member Left Right LW RW Bound.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation _ _ Member)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.ebinop_op]in Value.
 rewrite(maxn_idPl Bound) ?subnn ?zext0 in Value.
 rewrite -(ImmediateExtensionSemantics.fit_is_zero_extend n _ Bound RW)in Value.
 rewrite -(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ LW)in Value. exact Value.
Qed.
Lemma promoted_gate row:
 firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.gate row)store)=
 if is_zero(Store.acc(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.guard row)store)then zeros 64 else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.slice row)store).
Proof.
 have[_[Value _]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_gate view row. rewrite Value.
 case:(is_zero(Store.acc(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.guard row)store));last reflexivity.
 destruct row;reflexivity.
Qed.
Theorem selected_offset selected:
 low 3(Store.acc 45244%num store)=from_nat 3(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code selected) ->
 Store.acc 45346%num store=NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.shifted selected(Store.acc 45233%num store).
Proof.
 move=>Offset.
 have[T0[Gate0 W0]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_gate view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte0.
 have[T1[Gate1 W1]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_gate view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte1.
 have[T2[Gate2 W2]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_gate view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte2.
 have[T3[Gate3 W3]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_gate view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte3.
 have[T4[Gate4 W4]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_gate view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte4.
 have[T5[Gate5 W5]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_gate view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte5.
 have[T6[Gate6 W6]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_gate view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte6.
 have[T7[Gate7 W7]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_gate view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte7.
 have O1:=or_mixed 45388%num 45390%num 45389%num (NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte1)ltac:(member)T0 T1 W0 W1(NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width_bound NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte1).
 have OW1:size(Store.acc 45388%num store)=64 by rewrite O1 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O2:=or_mixed 45386%num 45388%num 45387%num (NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte2)ltac:(member)ltac:(typ) T2 OW1 W2(NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width_bound NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte2).
 have OW2:size(Store.acc 45386%num store)=64 by rewrite O2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O3:=or_mixed 45384%num 45386%num 45385%num (NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte3)ltac:(member)ltac:(typ) T3 OW2 W3(NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width_bound NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte3).
 have OW3:size(Store.acc 45384%num store)=64 by rewrite O3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O4:=or_mixed 45382%num 45384%num 45383%num (NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte4)ltac:(member)ltac:(typ) T4 OW3 W4(NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width_bound NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte4).
 have OW4:size(Store.acc 45382%num store)=64 by rewrite O4 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O5:=or_mixed 45380%num 45382%num 45381%num (NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte5)ltac:(member)ltac:(typ) T5 OW4 W5(NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width_bound NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte5).
 have OW5:size(Store.acc 45380%num store)=64 by rewrite O5 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O6:=or_mixed 45378%num 45380%num 45379%num (NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte6)ltac:(member)ltac:(typ) T6 OW5 W6(NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width_bound NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte6).
 have OW6:size(Store.acc 45378%num store)=64 by rewrite O6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O7:=or_mixed 45361%num 45378%num 45377%num (NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte7)ltac:(member)ltac:(typ) T7 OW6 W7(NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.width_bound NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte7).
 have Member:List.In(@Snode VarOrder.T 45346%num(@Eref VarOrder.T 45361%num))NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements by member.
 have NRef:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.member_pending _ Member).
 have[_ Alias]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NRef Logic.eq_refl.
 have SourceType:TE.vtyp 45361%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 cbn[LoFirrtl.type_of_fexpr]in Alias. rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Alias.
 rewrite Alias O7 O6 O5 O4 O3 O2 O1 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite(promoted_gate NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte0)(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.actual_guard view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte0 selected Offset).
 rewrite(promoted_gate NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte1)(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.actual_guard view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte1 selected Offset).
 rewrite(promoted_gate NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte2)(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.actual_guard view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte2 selected Offset).
 rewrite(promoted_gate NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte3)(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.actual_guard view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte3 selected Offset).
 rewrite(promoted_gate NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte4)(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.actual_guard view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte4 selected Offset).
 rewrite(promoted_gate NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte5)(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.actual_guard view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte5 selected Offset).
 rewrite(promoted_gate NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte6)(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.actual_guard view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte6 selected Offset).
 rewrite(promoted_gate NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte7)(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.actual_guard view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte7 selected Offset).
 have[_[Slice0 _]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_slice view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte0.
 have[_[Slice1 _]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_slice view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte1.
 have[_[Slice2 _]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_slice view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte2.
 have[_[Slice3 _]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_slice view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte3.
 have[_[Slice4 _]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_slice view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte4.
 have[_[Slice5 _]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_slice view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte5.
 have[_[Slice6 _]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_slice view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte6.
 have[_[Slice7 _]]:=NutProof.DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.actual_slice view NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte7.
 rewrite Slice0 Slice1 Slice2 Slice3 Slice4 Slice5 Slice6 Slice7.
 destruct selected;cbn[NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.hit NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code];
 repeat(first[rewrite NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.or_left_fit|rewrite NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.or_right_fit|rewrite NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.or_zero|rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent|rewrite fit_zero64]).
 - exact(promote_slice NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte0(Store.acc 45233%num store)).
 - exact(promote_slice NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte1(Store.acc 45233%num store)).
 - exact(promote_slice NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte2(Store.acc 45233%num store)).
 - exact(promote_slice NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte3(Store.acc 45233%num store)).
 - exact(promote_slice NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte4(Store.acc 45233%num store)).
 - exact(promote_slice NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte5(Store.acc 45233%num store)).
 - exact(promote_slice NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte6(Store.acc 45233%num store)).
 - exact(promote_slice NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte7(Store.acc 45233%num store)).
Qed.
Theorem actual_offset_cases:exists selected,
 low 3(Store.acc 45244%num store)=from_nat 3(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code selected) /\
 Store.acc 45346%num store=NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.shifted selected(Store.acc 45233%num store).
Proof.
 have[selected Offset]:=NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.exhaustive(Store.acc 45244%num store).
 exists selected. split;first exact Offset. exact(selected_offset selected Offset).
Qed.
Theorem actual_narrow_shape kind:
 Store.acc 44954%num store=from_nat 7(DUTLoadFormatGuards.DUTLoadFormatGuards.code kind) ->
 exists selected,low 3(Store.acc 45244%num store)=from_nat 3(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code selected) /\
 Store.acc 45303%num store=NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.shifted selected(Store.acc 45233%num store)).
Proof.
 move=>Function. have[selected[Offset Data]]:=actual_offset_cases.
 exists selected. split;first exact Offset.
 by rewrite(NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.actual_narrow_format view kind Function)Data.
Qed.
End Actual.
Print Assumptions actual_narrow_shape.
End DUTLoadByteOffsetSelect.
