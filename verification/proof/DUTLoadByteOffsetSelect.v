From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone ImmediateExtensionSemantics.
From NutProof Require DUTLoadResultRouteBindings DUTLoadByteOffsetGuards DUTLoadByteOffsetSlices DUTLoadByteOffsetFoldTypes DUTLoadNarrowFormatSelect.
Module DUTLoadByteOffsetSelect.
Module B:=DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.
Module G:=DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.
Module S:=DUTLoadByteOffsetSlices.DUTLoadByteOffsetSlices.
Module T:=DUTLoadByteOffsetFoldTypes.DUTLoadByteOffsetFoldTypes.
Module N:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma promote_slice row word:
 C.fit(Fuint 64)(extract 63(8*G.code row)word)=G.shifted row word.
Proof.
 have Width:size(extract 63(8*G.code row)word)=S.width row by rewrite size_extract.
 rewrite(ImmediateExtensionSemantics.fit_is_zero_extend (S.width row)_ (S.width_bound row)Width).
 destruct row;reflexivity.
Qed.
Lemma fit_zero64:C.fit(Fuint 64)(zeros 64)=zeros 64.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=unfold B.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=apply T.actual_type;unfold T.targets;cbn[List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Let store:=A.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)B.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)store sink expr.
Proof. move=>Member. exact(V.view_nodes view _ _ (B.member_pending _ Member)). Qed.
Lemma or_mixed sink left right n:
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)))B.statements ->
 TE.vtyp left(V.view_types view)=Fuint 64 ->TE.vtyp right(V.view_types view)=Fuint n ->
 size(Store.acc left store)=64 ->size(Store.acc right store)=n ->n<=64 ->
 Store.acc sink store=C.fit(Fuint 64)(orB(C.fit(Fuint 64)(Store.acc left store))(C.fit(Fuint 64)(Store.acc right store))).
Proof.
 move=>Member Left Right LW RW Bound.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (equation _ _ Member)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !P.value_ref in Value. cbn[LoFirrtl.ebinop_op]in Value.
 rewrite(maxn_idPl Bound) ?subnn ?zext0 in Value.
 rewrite -(ImmediateExtensionSemantics.fit_is_zero_extend n _ Bound RW)in Value.
 rewrite -(P.fit_at_width 64 _ LW)in Value. exact Value.
Qed.
Lemma promoted_gate row:
 C.fit(Fuint 64)(Store.acc(S.gate row)store)=
 if is_zero(Store.acc(G.guard row)store)then zeros 64 else C.fit(Fuint 64)(Store.acc(S.slice row)store).
Proof.
 have[_[Value _]]:=S.actual_gate view row. rewrite Value.
 case:(is_zero(Store.acc(G.guard row)store));last reflexivity.
 destruct row;reflexivity.
Qed.
Theorem selected_offset selected:
 low 3(Store.acc 45244%num store)=from_nat 3(G.code selected) ->
 Store.acc 45346%num store=G.shifted selected(Store.acc 45233%num store).
Proof.
 move=>Offset.
 have[T0[Gate0 W0]]:=S.actual_gate view G.Byte0.
 have[T1[Gate1 W1]]:=S.actual_gate view G.Byte1.
 have[T2[Gate2 W2]]:=S.actual_gate view G.Byte2.
 have[T3[Gate3 W3]]:=S.actual_gate view G.Byte3.
 have[T4[Gate4 W4]]:=S.actual_gate view G.Byte4.
 have[T5[Gate5 W5]]:=S.actual_gate view G.Byte5.
 have[T6[Gate6 W6]]:=S.actual_gate view G.Byte6.
 have[T7[Gate7 W7]]:=S.actual_gate view G.Byte7.
 have O1:=or_mixed 45388%num 45390%num 45389%num (S.width G.Byte1)ltac:(member)T0 T1 W0 W1(S.width_bound G.Byte1).
 have OW1:size(Store.acc 45388%num store)=64 by rewrite O1 P.fit_uint_low size_low.
 have O2:=or_mixed 45386%num 45388%num 45387%num (S.width G.Byte2)ltac:(member)ltac:(typ) T2 OW1 W2(S.width_bound G.Byte2).
 have OW2:size(Store.acc 45386%num store)=64 by rewrite O2 P.fit_uint_low size_low.
 have O3:=or_mixed 45384%num 45386%num 45385%num (S.width G.Byte3)ltac:(member)ltac:(typ) T3 OW2 W3(S.width_bound G.Byte3).
 have OW3:size(Store.acc 45384%num store)=64 by rewrite O3 P.fit_uint_low size_low.
 have O4:=or_mixed 45382%num 45384%num 45383%num (S.width G.Byte4)ltac:(member)ltac:(typ) T4 OW3 W4(S.width_bound G.Byte4).
 have OW4:size(Store.acc 45382%num store)=64 by rewrite O4 P.fit_uint_low size_low.
 have O5:=or_mixed 45380%num 45382%num 45381%num (S.width G.Byte5)ltac:(member)ltac:(typ) T5 OW4 W5(S.width_bound G.Byte5).
 have OW5:size(Store.acc 45380%num store)=64 by rewrite O5 P.fit_uint_low size_low.
 have O6:=or_mixed 45378%num 45380%num 45379%num (S.width G.Byte6)ltac:(member)ltac:(typ) T6 OW5 W6(S.width_bound G.Byte6).
 have OW6:size(Store.acc 45378%num store)=64 by rewrite O6 P.fit_uint_low size_low.
 have O7:=or_mixed 45361%num 45378%num 45377%num (S.width G.Byte7)ltac:(member)ltac:(typ) T7 OW6 W7(S.width_bound G.Byte7).
 have Member:List.In(@Snode VarOrder.T 45346%num(@Eref VarOrder.T 45361%num))B.statements by member.
 have NRef:=V.view_nodes view _ _ (B.member_pending _ Member).
 have[_ Alias]:=P.node_legacy choices phase[::]_ _ _ _ NRef Logic.eq_refl.
 have SourceType:TE.vtyp 45361%num(V.view_types view)=Fuint 64 by typ.
 cbn[LoFirrtl.type_of_fexpr]in Alias. rewrite SourceType P.value_ref in Alias.
 rewrite Alias O7 O6 O5 O4 O3 O2 O1 !P.fit_idempotent.
 rewrite(promoted_gate G.Byte0)(G.actual_guard view G.Byte0 selected Offset).
 rewrite(promoted_gate G.Byte1)(G.actual_guard view G.Byte1 selected Offset).
 rewrite(promoted_gate G.Byte2)(G.actual_guard view G.Byte2 selected Offset).
 rewrite(promoted_gate G.Byte3)(G.actual_guard view G.Byte3 selected Offset).
 rewrite(promoted_gate G.Byte4)(G.actual_guard view G.Byte4 selected Offset).
 rewrite(promoted_gate G.Byte5)(G.actual_guard view G.Byte5 selected Offset).
 rewrite(promoted_gate G.Byte6)(G.actual_guard view G.Byte6 selected Offset).
 rewrite(promoted_gate G.Byte7)(G.actual_guard view G.Byte7 selected Offset).
 have[_[Slice0 _]]:=S.actual_slice view G.Byte0.
 have[_[Slice1 _]]:=S.actual_slice view G.Byte1.
 have[_[Slice2 _]]:=S.actual_slice view G.Byte2.
 have[_[Slice3 _]]:=S.actual_slice view G.Byte3.
 have[_[Slice4 _]]:=S.actual_slice view G.Byte4.
 have[_[Slice5 _]]:=S.actual_slice view G.Byte5.
 have[_[Slice6 _]]:=S.actual_slice view G.Byte6.
 have[_[Slice7 _]]:=S.actual_slice view G.Byte7.
 rewrite Slice0 Slice1 Slice2 Slice3 Slice4 Slice5 Slice6 Slice7.
 destruct selected;cbn[G.hit G.code];
 repeat(first[rewrite N.or_left_fit|rewrite N.or_right_fit|rewrite N.or_zero|rewrite P.fit_idempotent|rewrite fit_zero64]).
 - exact(promote_slice G.Byte0(Store.acc 45233%num store)).
 - exact(promote_slice G.Byte1(Store.acc 45233%num store)).
 - exact(promote_slice G.Byte2(Store.acc 45233%num store)).
 - exact(promote_slice G.Byte3(Store.acc 45233%num store)).
 - exact(promote_slice G.Byte4(Store.acc 45233%num store)).
 - exact(promote_slice G.Byte5(Store.acc 45233%num store)).
 - exact(promote_slice G.Byte6(Store.acc 45233%num store)).
 - exact(promote_slice G.Byte7(Store.acc 45233%num store)).
Qed.
Theorem actual_offset_cases:exists selected,
 low 3(Store.acc 45244%num store)=from_nat 3(G.code selected) /\
 Store.acc 45346%num store=G.shifted selected(Store.acc 45233%num store).
Proof.
 have[selected Offset]:=G.exhaustive(Store.acc 45244%num store).
 exists selected. split;first exact Offset. exact(selected_offset selected Offset).
Qed.
Theorem actual_narrow_shape kind:
 Store.acc 44954%num store=from_nat 7(DUTLoadFormatGuards.DUTLoadFormatGuards.code kind) ->
 exists selected,low 3(Store.acc 45244%num store)=from_nat 3(G.code selected) /\
 Store.acc 45303%num store=N.calculate kind(G.shifted selected(Store.acc 45233%num store)).
Proof.
 move=>Function. have[selected[Offset Data]]:=actual_offset_cases.
 exists selected. split;first exact Offset.
 by rewrite(N.actual_narrow_format view kind Function)Data.
Qed.
End Actual.
Print Assumptions actual_narrow_shape.
End DUTLoadByteOffsetSelect.
