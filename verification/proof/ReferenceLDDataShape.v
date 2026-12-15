From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require ReferenceLDDataBindings ReferenceLDDataTypes.
Module ReferenceLDDataShape.






Definition read_shift address value:=shrB(to_nat(cat(zeros 3)(low 3 address)))value.
Lemma read_shift_size address value:size value=64 ->size(read_shift address value)=64.
Proof. move=>Width. by rewrite /read_shift size_shrB Width. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=apply NutProof.ReferenceLDDataTypes.ReferenceLDDataTypes.node_type;unfold NutProof.ReferenceLDDataTypes.ReferenceLDDataTypes.targets;cbn[List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store sink expr.
Proof. move=>Member. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.member_pending _ Member)). Qed.
Lemma extract64 sink source:
 List.In(@Snode VarOrder.T sink(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T source)))NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.statements ->
 Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc source store).
Proof.
 move=>Member.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (equation _ _ Member)Logic.eq_refl.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc source store)))in Value.
 have Extract word:extract 63 0 word=low 64 word.
 { symmetry. exact(@low_as_extract 64 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Value;last reflexivity.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact Value.
Qed.
Theorem actual_raw:
 TE.vtyp 24316%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\size(Store.acc 24316%num store)=64.
Proof.
 have SourceType:TE.vtyp 9771%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.wire_type;unfold NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.wires;cbn[List.In];tauto. }
 have N:=equation 24316%num (@Eref VarOrder.T 9771%num)ltac:(member).
 have[WireType Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in WireType,Value. rewrite SourceType in WireType,Value.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. split;first exact WireType.
 by rewrite Value NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem actual_mask:Store.acc 28504%num store=ones 64.
Proof.
 have E:=equation 28691%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 7)(from_nat 7 64))(@Econst VarOrder.T(Fuint 7)(from_nat 7 64)))ltac:(member).
 have[_ Compare]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E Logic.eq_refl.
 change(Store.acc 28691%num store=[::true])in Compare.
 have N:=equation 28504%num (@Emux VarOrder.T(@Eref VarOrder.T 28691%num)(@Econst VarOrder.T(Fuint 64)(ones 64))(@Eref VarOrder.T 28690%num))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 have Right:TE.vtyp 28690%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 (@Eref VarOrder.T 28691%num)(@Econst VarOrder.T(Fuint 64)(ones 64))(@Eref VarOrder.T 28690%num)store(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl Right)in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Right NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Compare NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 change(Store.acc 28504%num store=ones 64)in Value. exact Value.
Qed.
Theorem actual_amount:
 TE.vtyp 28506%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 /\
 Store.acc 28506%num store=cat(zeros 3)(low 3(Store.acc 28509%num store)).
Proof.
 have N:=equation 28697%num (@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 28509%num))ltac:(member).
 have[WireType Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 change(TE.vtyp 28697%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3)in WireType.
 change(Store.acc 28697%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(extract 2 0(Store.acc 28509%num store)))in Value.
 have Extract word:extract 2 0 word=low 3 word.
 { symmetry. exact(@low_as_extract 3 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Value;last reflexivity.
 have Width:size(Store.acc 28697%num store)=3 by rewrite Value size_low.
 have NS:=equation 28506%num (@Eprim_unop VarOrder.T(Ushl 3)(@Eref VarOrder.T 28697%num))ltac:(member).
 have[SType SValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NS Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in SType,SValue. rewrite WireType in SType,SValue.
 change(Store.acc 28506%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 6)(cat(zeros 3)(Store.acc 28697%num store)))in SValue.
 have SW:size(cat(zeros 3)(Store.acc 28697%num store))=6 by rewrite size_cat size_zeros Width.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 6 _ SW)Value in SValue.
 split;[exact SType|exact SValue].
Qed.
Theorem actual_leaf:
 Store.acc 28499%num store=read_shift(Store.acc 28509%num store)(Store.acc 24316%num store).
Proof.
 have[RawType RawWidth]:=actual_raw.
 have[AmountType Amount]:=actual_amount.
 have NShift:=equation 28505%num (@Eprim_binop VarOrder.T Bdshr(@Eref VarOrder.T 24316%num)(@Eref VarOrder.T 28506%num))ltac:(member).
 have[_ Shift]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NShift Logic.eq_refl.
 rewrite value_binary in Shift. cbn[LoFirrtl.type_of_fexpr]in Shift.
 rewrite RawType AmountType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Shift. cbn[LoFirrtl.ebinop_op]in Shift.
 have ShiftWidth:size(shrB(to_nat(Store.acc 28506%num store))(Store.acc 24316%num store))=64 by rewrite size_shrB RawWidth.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ ShiftWidth)in Shift.
 have WShift:size(Store.acc 28505%num store)=64 by rewrite Shift;exact ShiftWidth.
 have MaskType:TE.vtyp 28504%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 have DataType:TE.vtyp 28505%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 have NAnd:=equation 28503%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 28505%num)(@Eref VarOrder.T 28504%num))ltac:(member).
 have[_ And]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NAnd Logic.eq_refl.
 rewrite value_binary in And. cbn[LoFirrtl.type_of_fexpr]in And.
 rewrite DataType MaskType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in And. cbn[LoFirrtl.ebinop_op]in And.
 rewrite ?maxnn ?subnn ?zext0 actual_mask in And.
 have Keep:=andB1(Store.acc 28505%num store). rewrite WShift in Keep.
 rewrite Keep(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ WShift)in And.
 have E1:=extract64 28501%num 28503%num ltac:(member).
 have E0:=extract64 28500%num 28501%num ltac:(member).
 have NAlias:=equation 28499%num (@Eref VarOrder.T 28500%num)ltac:(member).
 have[_ Alias]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NAlias Logic.eq_refl.
 have SourceType:TE.vtyp 28500%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 cbn[LoFirrtl.type_of_fexpr]in Alias. rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Alias.
 rewrite Alias E0 E1 And Shift Amount !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(read_shift_size _ _ RawWidth).
Qed.
End Actual.
Print Assumptions actual_leaf.
End ReferenceLDDataShape.
