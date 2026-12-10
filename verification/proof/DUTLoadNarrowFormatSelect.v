From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLoadResultRouteBindings DUTLoadFormatSelectorTypes DUTLoadFormatGuards DUTLoadSignedFormats DUTLoadUnsignedFormats.
Module DUTLoadNarrowFormatSelect.
Module B:=DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.
Module T:=DUTLoadFormatSelectorTypes.DUTLoadFormatSelectorTypes.
Module G:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module S:=DUTLoadSignedFormats.DUTLoadSignedFormats.
Module U:=DUTLoadUnsignedFormats.DUTLoadUnsignedFormats.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition calculate k word:=match k with
 G.SignedByte=>sext 56(low 8 word)|G.SignedHalf=>sext 48(low 16 word)|G.SignedWord=>sext 32(low 32 word)|
 G.UnsignedByte=>zext 56(low 8 word)|G.UnsignedHalf=>zext 48(low 16 word)|G.UnsignedWord=>zext 32(low 32 word)end.
Lemma calculate_size k word:size(calculate k word)=64.
Proof. destruct k;unfold calculate;first[by rewrite size_sext size_low|by rewrite size_zext size_low]. Qed.
Lemma or_left_fit word:C.fit(Fuint 64)(orB(zeros 64)(C.fit(Fuint 64)word))=C.fit(Fuint 64)word.
Proof.
 have Width:size(C.fit(Fuint 64)word)=64 by rewrite P.fit_uint_low size_low.
 have Same:=or0B(C.fit(Fuint 64)word). rewrite Width in Same.
 by rewrite Same P.fit_idempotent.
Qed.
Lemma or_right_fit word:C.fit(Fuint 64)(orB(C.fit(Fuint 64)word)(zeros 64))=C.fit(Fuint 64)word.
Proof.
 have Width:size(C.fit(Fuint 64)word)=64 by rewrite P.fit_uint_low size_low.
 have Same:=orB0(C.fit(Fuint 64)word). rewrite Width in Same.
 by rewrite Same P.fit_idempotent.
Qed.
Lemma or_zero:C.fit(Fuint 64)(orB(zeros 64)(zeros 64))=zeros 64.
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
Lemma gate64 sink guard source:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint 1)[::false])))B.statements ->
 TE.vtyp source(V.view_types view)=Fuint 64 ->
 Store.acc sink store=if is_zero(Store.acc guard store)then zeros 64 else C.fit(Fuint 64)(Store.acc source store).
Proof.
 move=>Member SourceType.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (equation _ _ Member)Logic.eq_refl.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType !P.value_ref !P.value_literal in Value.
 change(Store.acc sink store=C.fit(Fuint 64)(if ~~is_zero(Store.acc guard store)then zext 0(Store.acc source store)else zext 63(zext 0[::false])))in Value.
 rewrite !zext0 in Value.
 case:(is_zero(Store.acc guard store))in Value|-*;exact Value.
Qed.
Lemma or64 sink left right:
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)))B.statements ->
 TE.vtyp left(V.view_types view)=Fuint 64 ->TE.vtyp right(V.view_types view)=Fuint 64 ->
 Store.acc sink store=C.fit(Fuint 64)(orB(Store.acc left store)(Store.acc right store)).
Proof.
 move=>Member Left Right.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (equation _ _ Member)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !P.value_ref in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite ?maxnn ?subnn ?zext0 in Value.
 change(Store.acc sink store=C.fit(Fuint 64)(orB(Store.acc left store)(Store.acc right store)))in Value.
 exact Value.
Qed.
Theorem actual_narrow_format selected:
 Store.acc 44954%num store=from_nat 7(G.code selected) ->
 Store.acc 45303%num store=calculate selected(Store.acc 45346%num store).
Proof.
 move=>Function.
 have B8:=gate64 45332%num 45344%num 45343%num ltac:(member)ltac:(typ).
 have B16:=gate64 45331%num 45342%num 45341%num ltac:(member)ltac:(typ).
 have B32:=gate64 45329%num 45340%num 45339%num ltac:(member)ltac:(typ).
 have U8:=gate64 45327%num 45338%num 45337%num ltac:(member)ltac:(typ).
 have U16:=gate64 45325%num 45336%num 45335%num ltac:(member)ltac:(typ).
 have U32:=gate64 45323%num 45334%num 45333%num ltac:(member)ltac:(typ).
 have O1:=or64 45330%num 45332%num 45331%num ltac:(member)ltac:(typ)ltac:(typ).
 have O2:=or64 45328%num 45330%num 45329%num ltac:(member)ltac:(typ)ltac:(typ).
 have O3:=or64 45326%num 45328%num 45327%num ltac:(member)ltac:(typ)ltac:(typ).
 have O4:=or64 45324%num 45326%num 45325%num ltac:(member)ltac:(typ)ltac:(typ).
 have O5:=or64 45305%num 45324%num 45323%num ltac:(member)ltac:(typ)ltac:(typ).
 have N:=equation 45303%num (@Eref VarOrder.T 45305%num)ltac:(member).
 have[_ Alias]:=P.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 have SourceType:TE.vtyp 45305%num(V.view_types view)=Fuint 64 by typ.
 cbn[LoFirrtl.type_of_fexpr]in Alias. rewrite SourceType P.value_ref in Alias.
 rewrite Alias O5 O4 O3 O2 O1 B8 B16 B32 U8 U16 U32.
 rewrite(G.actual_guard view G.SignedByte selected Function)(G.actual_guard view G.SignedHalf selected Function)(G.actual_guard view G.SignedWord selected Function)(G.actual_guard view G.UnsignedByte selected Function)(G.actual_guard view G.UnsignedHalf selected Function)(G.actual_guard view G.UnsignedWord selected Function).
 rewrite(S.signed8 view)(S.signed16 view)(S.signed32 view)(U.unsigned8 view)(U.unsigned16 view)(U.unsigned32 view).
 destruct selected;cbn[G.hit G.code calculate];
 repeat(first[rewrite or_left_fit|rewrite or_right_fit|rewrite or_zero|rewrite P.fit_idempotent]);
 apply P.fit_at_width;first[by rewrite size_sext size_low|by rewrite size_zext size_low].
Qed.
End Actual.
Print Assumptions actual_narrow_format.
End DUTLoadNarrowFormatSelect.
