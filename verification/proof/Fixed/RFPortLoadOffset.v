From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortLoadBindings RFPortLoadFormats RFPortLoadSelect RFPortDivUnsignedWord.
Module LoadPaddingMath.
Theorem fit_is_zero_extend width word : width <= 64 -> size word = width ->
 LoCircuit.LoCircuit.fit (Fuint 64) word = zext (64-width) word.
Proof.
 intros Bound Width.
 have Expanded : size (zext (64-width) word) = 64 by rewrite size_zext Width (subnKC Bound).
 cbn [LoCircuit.LoCircuit.fit sizeof_fgtyp]. rewrite Width.
 rewrite <-Expanded at 1. exact (take_size _).
Qed.
End LoadPaddingMath.
Module DUTLoadByteOffsetGuards.
Inductive offset:=Byte0|Byte1|Byte2|Byte3|Byte4|Byte5|Byte6|Byte7.
Definition code b:=match b with Byte0=>0|Byte1=>1|Byte2=>2|Byte3=>3|Byte4=>4|Byte5=>5|Byte6=>6|Byte7=>7 end.
Definition literal_width b:=match b with Byte0|Byte1=>1|Byte2|Byte3=>2|_=>3 end.
Definition guard b:VarOrder.T:=match b with Byte0=>80621%num|Byte1=>80619%num|Byte2=>80617%num|Byte3=>80615%num|Byte4=>80613%num|Byte5=>80611%num|Byte6=>80609%num|Byte7=>80607%num end.
Definition hit row selected:=if code row==code selected then[::true]else[::false].
Definition shifted b word:=zext(8*code b)(extract 63(8*code b)word).





Lemma exhaustive word:exists selected,low 3 word=from_nat 3(code selected).
Proof.
 have Width:=size_low 3 word.
 case Word:(low 3 word)=>[|a[|b[|c tail]]]in Width;try discriminate Width.
 destruct tail as[|d rest];last discriminate Width.
 rewrite ?Word.
 destruct a,b,c;
 first[exists Byte0;reflexivity|exists Byte1;reflexivity|exists Byte2;reflexivity|exists Byte3;reflexivity|exists Byte4;reflexivity|exists Byte5;reflexivity|exists Byte6;reflexivity|exists Byte7;reflexivity].
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.lane_store view.
Theorem actual_offset:
 TE.vtyp 80622%num(ActualFlatEdgeView.view_types view)=Fuint 3 /\Store.acc 80622%num store=low 3(Store.acc 80459%num store).
Proof.
 have Member:List.In(@Snode VarOrder.T 80622%num(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 80459%num)))DUTLoadResultRouteBindings.statements by member.
 have N:=ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member).
 have[WireType Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 split;first exact WireType.
 change(Store.acc 80622%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(extract 2 0(Store.acc 80459%num store)))in Value.
 have Extract word:extract 2 0 word=low 3 word.
 { symmetry. exact(@low_as_extract 3 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Value;[exact Value|reflexivity].
Qed.
Theorem actual_guard row selected:
 low 3(Store.acc 80459%num store)=from_nat 3(code selected) ->
 Store.acc(guard row)store=hit row selected.
Proof.
 move=>Offset.
 have[SourceType Source]:=actual_offset.
 have Member:List.In(@Snode VarOrder.T(guard row)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(literal_width row))(from_nat(literal_width row)(code row)))(@Eref VarOrder.T 80622%num)))DUTLoadResultRouteBindings.statements.
 { destruct row;unfold guard,literal_width,code;member. }
 have N:=ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Source Offset in Value.
 destruct row,selected;exact Value.
Qed.
Theorem actual_guard_cases:exists selected,
 low 3(Store.acc 80459%num store)=from_nat 3(code selected) /\
 forall row,Store.acc(guard row)store=hit row selected.
Proof.
 have[selected Offset]:=exhaustive(Store.acc 80459%num store).
 exists selected. split;first exact Offset. move=>row. exact(actual_guard row selected Offset).
Qed.
End Actual.
Print Assumptions actual_guard_cases.
End DUTLoadByteOffsetGuards.
Module DUTLoadByteOffsetSlices.







Definition width row:=63-8*DUTLoadByteOffsetGuards.code row+1.
Definition slice row:VarOrder.T:=match row with DUTLoadByteOffsetGuards.Byte0=>80620%num|DUTLoadByteOffsetGuards.Byte1=>80618%num|DUTLoadByteOffsetGuards.Byte2=>80616%num|DUTLoadByteOffsetGuards.Byte3=>80614%num|DUTLoadByteOffsetGuards.Byte4=>80612%num|DUTLoadByteOffsetGuards.Byte5=>80610%num|DUTLoadByteOffsetGuards.Byte6=>80608%num|DUTLoadByteOffsetGuards.Byte7=>80606%num end.
Definition gate row:VarOrder.T:=match row with DUTLoadByteOffsetGuards.Byte0=>80605%num|DUTLoadByteOffsetGuards.Byte1=>80604%num|DUTLoadByteOffsetGuards.Byte2=>80602%num|DUTLoadByteOffsetGuards.Byte3=>80600%num|DUTLoadByteOffsetGuards.Byte4=>80598%num|DUTLoadByteOffsetGuards.Byte5=>80596%num|DUTLoadByteOffsetGuards.Byte6=>80594%num|DUTLoadByteOffsetGuards.Byte7=>80592%num end.
Lemma width_bound row:width row<=64.
Proof. destruct row;reflexivity. Qed.
Lemma max_width row:maxn(width row)1=width row.
Proof. destruct row;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.lane_store view.
Theorem actual_slice row:
 TE.vtyp(slice row)(ActualFlatEdgeView.view_types view)=Fuint(width row) /\
 Store.acc(slice row)store=extract 63(8*DUTLoadByteOffsetGuards.code row)(Store.acc 80448%num store) /\size(Store.acc(slice row)store)=width row.
Proof.
 have Member:List.In(@Snode VarOrder.T(slice row)(@Eprim_unop VarOrder.T(Uextr 63(8*DUTLoadByteOffsetGuards.code row))(@Eref VarOrder.T 80448%num)))DUTLoadResultRouteBindings.statements.
 { destruct row;unfold slice,DUTLoadByteOffsetGuards.code;member. }
 have N:=ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member).
 have[WireType Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 change(TE.vtyp(slice row)(ActualFlatEdgeView.view_types view)=Fuint(width row))in WireType.
 change(Store.acc(slice row)store=firrtl.LoCircuit.LoCircuit.fit(Fuint(width row))(extract 63(8*DUTLoadByteOffsetGuards.code row)(Store.acc 80448%num store)))in Value.
 rewrite(Word32SignExtensionDirectCone.fit_extract (width row)63(8*DUTLoadByteOffsetGuards.code row)_ Logic.eq_refl)in Value.
 split;first exact WireType. split;first exact Value.
 by rewrite Value size_extract.
Qed.
Theorem actual_gate row:
 TE.vtyp(gate row)(ActualFlatEdgeView.view_types view)=Fuint(width row) /\
 Store.acc(gate row)store=(if is_zero(Store.acc(DUTLoadByteOffsetGuards.guard row)store)then zeros(width row)else Store.acc(slice row)store) /\
 size(Store.acc(gate row)store)=width row.
Proof.
 have[SourceType[Source SourceWidth]]:=actual_slice row.
 have Member:List.In(@Snode VarOrder.T(gate row)(@Emux VarOrder.T(@Eref VarOrder.T(DUTLoadByteOffsetGuards.guard row))(@Eref VarOrder.T(slice row))(@Econst VarOrder.T(Fuint 1)[::false])))DUTLoadResultRouteBindings.statements.
 { destruct row;unfold gate,DUTLoadByteOffsetGuards.guard,slice;member. }
 have N:=ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member).
 have[WireType Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in WireType. rewrite SourceType(max_width row)in WireType.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType(max_width row)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?subnn ?zext0 in Value.
 have MaxNat:Nat.max(width row)1=width row.
 { destruct row;reflexivity. }
 rewrite MaxNat !subnn ?zext0 in Value.
 have GateValue:Store.acc(gate row)store=if is_zero(Store.acc(DUTLoadByteOffsetGuards.guard row)store)then zeros(width row)else Store.acc(slice row)store.
 { case Active:(is_zero(Store.acc(DUTLoadByteOffsetGuards.guard row)store))in Value|-*.
   - destruct row;exact Value.
   - rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ SourceWidth)in Value. exact Value. }
 split;first exact WireType. split;first exact GateValue.
 rewrite GateValue. case:(is_zero(Store.acc(DUTLoadByteOffsetGuards.guard row)store));[apply size_zeros|exact SourceWidth].
Qed.
End Actual.
End DUTLoadByteOffsetSlices.
Module DUTLoadByteOffsetFoldTypes.


Definition targets:seq VarOrder.T:=[::80603%num;80601%num;80599%num;80597%num;80595%num;80593%num;80576%num;80561%num].
Lemma certificate:check_type_targets targets(Fuint 64)(propagate_node_types DUTLoadFormatSelectorTypes.nodes(frontier_type_table DUTLoadFormatSelectorTypes.frontiers_table))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem actual_type choices phase previous inputs states(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 apply(checked_type_targets_sound DUTLoadFormatSelectorTypes.frontiers_table DUTLoadFormatSelectorTypes.nodes targets(Fuint 64)(ActualFlatEdgeView.view_types view)).
 - exact(DUTLoadFormatSelectorTypes.frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.view_types view)(firrtl.LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.view_state view))DUTLoadFormatSelectorTypes.nodes(DUTLoadFormatSelectorTypes.equations choices phase previous inputs states view)).
 - exact certificate.
Qed.
End DUTLoadByteOffsetFoldTypes.
Module DUTLoadByteOffsetSelect.









Lemma promote_slice row word:
 firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(extract 63(8*DUTLoadByteOffsetGuards.code row)word)=DUTLoadByteOffsetGuards.shifted row word.
Proof.
 have Width:size(extract 63(8*DUTLoadByteOffsetGuards.code row)word)=DUTLoadByteOffsetSlices.width row by rewrite size_extract.
 rewrite(LoadPaddingMath.fit_is_zero_extend (DUTLoadByteOffsetSlices.width row)_ (DUTLoadByteOffsetSlices.width_bound row)Width).
 destruct row;reflexivity.
Qed.
Lemma fit_zero64:firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zeros 64)=zeros 64.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=apply DUTLoadByteOffsetFoldTypes.actual_type;unfold DUTLoadByteOffsetFoldTypes.targets;cbn[List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)DUTLoadResultRouteBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)store sink expr.
Proof. move=>Member. exact(ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member)). Qed.
Lemma or_mixed sink left right n:
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)))DUTLoadResultRouteBindings.statements ->
 TE.vtyp left(ActualFlatEdgeView.view_types view)=Fuint 64 ->TE.vtyp right(ActualFlatEdgeView.view_types view)=Fuint n ->
 size(Store.acc left store)=64 ->size(Store.acc right store)=n ->n<=64 ->
 Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(orB(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc left store))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc right store))).
Proof.
 move=>Member Left Right LW RW Bound.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation _ _ Member)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.ebinop_op]in Value.
 rewrite(maxn_idPl Bound) ?subnn ?zext0 in Value.
 rewrite -(LoadPaddingMath.fit_is_zero_extend n _ Bound RW)in Value.
 rewrite -(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ LW)in Value. exact Value.
Qed.
Lemma promoted_gate row:
 firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(DUTLoadByteOffsetSlices.gate row)store)=
 if is_zero(Store.acc(DUTLoadByteOffsetGuards.guard row)store)then zeros 64 else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(DUTLoadByteOffsetSlices.slice row)store).
Proof.
 have[_[Value _]]:=DUTLoadByteOffsetSlices.actual_gate view row. rewrite Value.
 case:(is_zero(Store.acc(DUTLoadByteOffsetGuards.guard row)store));last reflexivity.
 destruct row;reflexivity.
Qed.
Theorem selected_offset selected:
 low 3(Store.acc 80459%num store)=from_nat 3(DUTLoadByteOffsetGuards.code selected) ->
 Store.acc 80561%num store=DUTLoadByteOffsetGuards.shifted selected(Store.acc 80448%num store).
Proof.
 move=>Offset.
 have[T0[Gate0 W0]]:=DUTLoadByteOffsetSlices.actual_gate view DUTLoadByteOffsetGuards.Byte0.
 have[T1[Gate1 W1]]:=DUTLoadByteOffsetSlices.actual_gate view DUTLoadByteOffsetGuards.Byte1.
 have[T2[Gate2 W2]]:=DUTLoadByteOffsetSlices.actual_gate view DUTLoadByteOffsetGuards.Byte2.
 have[T3[Gate3 W3]]:=DUTLoadByteOffsetSlices.actual_gate view DUTLoadByteOffsetGuards.Byte3.
 have[T4[Gate4 W4]]:=DUTLoadByteOffsetSlices.actual_gate view DUTLoadByteOffsetGuards.Byte4.
 have[T5[Gate5 W5]]:=DUTLoadByteOffsetSlices.actual_gate view DUTLoadByteOffsetGuards.Byte5.
 have[T6[Gate6 W6]]:=DUTLoadByteOffsetSlices.actual_gate view DUTLoadByteOffsetGuards.Byte6.
 have[T7[Gate7 W7]]:=DUTLoadByteOffsetSlices.actual_gate view DUTLoadByteOffsetGuards.Byte7.
 have O1:=or_mixed 80603%num 80605%num 80604%num (DUTLoadByteOffsetSlices.width DUTLoadByteOffsetGuards.Byte1)ltac:(member)T0 T1 W0 W1(DUTLoadByteOffsetSlices.width_bound DUTLoadByteOffsetGuards.Byte1).
 have OW1:size(Store.acc 80603%num store)=64 by rewrite O1 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O2:=or_mixed 80601%num 80603%num 80602%num (DUTLoadByteOffsetSlices.width DUTLoadByteOffsetGuards.Byte2)ltac:(member)ltac:(typ) T2 OW1 W2(DUTLoadByteOffsetSlices.width_bound DUTLoadByteOffsetGuards.Byte2).
 have OW2:size(Store.acc 80601%num store)=64 by rewrite O2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O3:=or_mixed 80599%num 80601%num 80600%num (DUTLoadByteOffsetSlices.width DUTLoadByteOffsetGuards.Byte3)ltac:(member)ltac:(typ) T3 OW2 W3(DUTLoadByteOffsetSlices.width_bound DUTLoadByteOffsetGuards.Byte3).
 have OW3:size(Store.acc 80599%num store)=64 by rewrite O3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O4:=or_mixed 80597%num 80599%num 80598%num (DUTLoadByteOffsetSlices.width DUTLoadByteOffsetGuards.Byte4)ltac:(member)ltac:(typ) T4 OW3 W4(DUTLoadByteOffsetSlices.width_bound DUTLoadByteOffsetGuards.Byte4).
 have OW4:size(Store.acc 80597%num store)=64 by rewrite O4 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O5:=or_mixed 80595%num 80597%num 80596%num (DUTLoadByteOffsetSlices.width DUTLoadByteOffsetGuards.Byte5)ltac:(member)ltac:(typ) T5 OW4 W5(DUTLoadByteOffsetSlices.width_bound DUTLoadByteOffsetGuards.Byte5).
 have OW5:size(Store.acc 80595%num store)=64 by rewrite O5 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O6:=or_mixed 80593%num 80595%num 80594%num (DUTLoadByteOffsetSlices.width DUTLoadByteOffsetGuards.Byte6)ltac:(member)ltac:(typ) T6 OW5 W6(DUTLoadByteOffsetSlices.width_bound DUTLoadByteOffsetGuards.Byte6).
 have OW6:size(Store.acc 80593%num store)=64 by rewrite O6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have O7:=or_mixed 80576%num 80593%num 80592%num (DUTLoadByteOffsetSlices.width DUTLoadByteOffsetGuards.Byte7)ltac:(member)ltac:(typ) T7 OW6 W7(DUTLoadByteOffsetSlices.width_bound DUTLoadByteOffsetGuards.Byte7).
 have Member:List.In(@Snode VarOrder.T 80561%num(@Eref VarOrder.T 80576%num))DUTLoadResultRouteBindings.statements by member.
 have NRef:=ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member).
 have[_ Alias]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NRef Logic.eq_refl.
 have SourceType:TE.vtyp 80576%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 cbn[LoFirrtl.type_of_fexpr]in Alias. rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Alias.
 rewrite Alias O7 O6 O5 O4 O3 O2 O1 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite(promoted_gate DUTLoadByteOffsetGuards.Byte0)(DUTLoadByteOffsetGuards.actual_guard view DUTLoadByteOffsetGuards.Byte0 selected Offset).
 rewrite(promoted_gate DUTLoadByteOffsetGuards.Byte1)(DUTLoadByteOffsetGuards.actual_guard view DUTLoadByteOffsetGuards.Byte1 selected Offset).
 rewrite(promoted_gate DUTLoadByteOffsetGuards.Byte2)(DUTLoadByteOffsetGuards.actual_guard view DUTLoadByteOffsetGuards.Byte2 selected Offset).
 rewrite(promoted_gate DUTLoadByteOffsetGuards.Byte3)(DUTLoadByteOffsetGuards.actual_guard view DUTLoadByteOffsetGuards.Byte3 selected Offset).
 rewrite(promoted_gate DUTLoadByteOffsetGuards.Byte4)(DUTLoadByteOffsetGuards.actual_guard view DUTLoadByteOffsetGuards.Byte4 selected Offset).
 rewrite(promoted_gate DUTLoadByteOffsetGuards.Byte5)(DUTLoadByteOffsetGuards.actual_guard view DUTLoadByteOffsetGuards.Byte5 selected Offset).
 rewrite(promoted_gate DUTLoadByteOffsetGuards.Byte6)(DUTLoadByteOffsetGuards.actual_guard view DUTLoadByteOffsetGuards.Byte6 selected Offset).
 rewrite(promoted_gate DUTLoadByteOffsetGuards.Byte7)(DUTLoadByteOffsetGuards.actual_guard view DUTLoadByteOffsetGuards.Byte7 selected Offset).
 have[_[Slice0 _]]:=DUTLoadByteOffsetSlices.actual_slice view DUTLoadByteOffsetGuards.Byte0.
 have[_[Slice1 _]]:=DUTLoadByteOffsetSlices.actual_slice view DUTLoadByteOffsetGuards.Byte1.
 have[_[Slice2 _]]:=DUTLoadByteOffsetSlices.actual_slice view DUTLoadByteOffsetGuards.Byte2.
 have[_[Slice3 _]]:=DUTLoadByteOffsetSlices.actual_slice view DUTLoadByteOffsetGuards.Byte3.
 have[_[Slice4 _]]:=DUTLoadByteOffsetSlices.actual_slice view DUTLoadByteOffsetGuards.Byte4.
 have[_[Slice5 _]]:=DUTLoadByteOffsetSlices.actual_slice view DUTLoadByteOffsetGuards.Byte5.
 have[_[Slice6 _]]:=DUTLoadByteOffsetSlices.actual_slice view DUTLoadByteOffsetGuards.Byte6.
 have[_[Slice7 _]]:=DUTLoadByteOffsetSlices.actual_slice view DUTLoadByteOffsetGuards.Byte7.
 rewrite Slice0 Slice1 Slice2 Slice3 Slice4 Slice5 Slice6 Slice7.
 destruct selected;cbn[DUTLoadByteOffsetGuards.hit DUTLoadByteOffsetGuards.code];
 repeat(first[rewrite DUTLoadNarrowFormatSelect.or_left_fit|rewrite DUTLoadNarrowFormatSelect.or_right_fit|rewrite DUTLoadNarrowFormatSelect.or_zero|rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent|rewrite fit_zero64]).
 - exact(promote_slice DUTLoadByteOffsetGuards.Byte0(Store.acc 80448%num store)).
 - exact(promote_slice DUTLoadByteOffsetGuards.Byte1(Store.acc 80448%num store)).
 - exact(promote_slice DUTLoadByteOffsetGuards.Byte2(Store.acc 80448%num store)).
 - exact(promote_slice DUTLoadByteOffsetGuards.Byte3(Store.acc 80448%num store)).
 - exact(promote_slice DUTLoadByteOffsetGuards.Byte4(Store.acc 80448%num store)).
 - exact(promote_slice DUTLoadByteOffsetGuards.Byte5(Store.acc 80448%num store)).
 - exact(promote_slice DUTLoadByteOffsetGuards.Byte6(Store.acc 80448%num store)).
 - exact(promote_slice DUTLoadByteOffsetGuards.Byte7(Store.acc 80448%num store)).
Qed.
Theorem actual_offset_cases:exists selected,
 low 3(Store.acc 80459%num store)=from_nat 3(DUTLoadByteOffsetGuards.code selected) /\
 Store.acc 80561%num store=DUTLoadByteOffsetGuards.shifted selected(Store.acc 80448%num store).
Proof.
 have[selected Offset]:=DUTLoadByteOffsetGuards.exhaustive(Store.acc 80459%num store).
 exists selected. split;first exact Offset. exact(selected_offset selected Offset).
Qed.
Theorem actual_narrow_shape kind:
 Store.acc 80169%num store=from_nat 7(DUTLoadFormatGuards.code kind) ->
 exists selected,low 3(Store.acc 80459%num store)=from_nat 3(DUTLoadByteOffsetGuards.code selected) /\
 Store.acc 80518%num store=DUTLoadNarrowFormatSelect.calculate kind(DUTLoadByteOffsetGuards.shifted selected(Store.acc 80448%num store)).
Proof.
 move=>Function. have[selected[Offset Data]]:=actual_offset_cases.
 exists selected. split;first exact Offset.
 by rewrite(DUTLoadNarrowFormatSelect.actual_narrow_format view kind Function)Data.
Qed.
End Actual.
Print Assumptions actual_narrow_shape.
End DUTLoadByteOffsetSelect.
