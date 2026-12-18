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
From NutFixed Require Import RFPortLoadBindings RFPortLoadFormats RFPortLoadSelect.
From NutProof Require Import ImmediatePayloadNodeSemantics DecoderMaskProjection.
From NutFixed Require Import RFPortLoadReferenceShift.
From NutFixed Require Import RFPortLoadExtraBindings.
Module RefLoadDouble.






Definition read_shift address value:=shrB(to_nat(cat(zeros 3)(low 3 address)))value.
Lemma read_shift_size address value:size value=64 ->size(read_shift address value)=64.
Proof. move=>Width. by rewrite /read_shift size_shrB Width. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold RefExtraBindings.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=apply RefExtraTypes.node_type;unfold RefExtraTypes.targets,RefExtraTypes.targets64;cbn[List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)RefExtraBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)store sink expr.
Proof. move=>Member. exact(ActualFlatEdgeView.view_nodes view _ _ (RefExtraBindings.pending _ Member)). Qed.
Lemma extract64 sink source:
 List.In(@Snode VarOrder.T sink(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T source)))RefExtraBindings.statements ->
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
 TE.vtyp 53066%num(ActualFlatEdgeView.view_types view)=Fuint 64 /\ size(Store.acc 53066%num store)=64.
Proof. exact(RefLoadShiftMath.actual_raw view). Qed.
Theorem actual_mask:Store.acc 59259%num store=ones 64.
Proof.
 have E:=equation 59263%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 7)(from_nat 7 64))(@Econst VarOrder.T(Fuint 7)(from_nat 7 64)))ltac:(member).
 have[_ Compare]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E Logic.eq_refl.
 change(Store.acc 59263%num store=[::true])in Compare.
 have N:=equation 59259%num (@Emux VarOrder.T(@Eref VarOrder.T 59263%num)(@Econst VarOrder.T(Fuint 64)(ones 64))(@Eref VarOrder.T 59262%num))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 have Right:TE.vtyp 59262%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 (@Eref VarOrder.T 59263%num)(@Econst VarOrder.T(Fuint 64)(ones 64))(@Eref VarOrder.T 59262%num)store(ActualFlatEdgeView.view_types view)Logic.eq_refl Right)in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Right NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Compare NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 change(Store.acc 59259%num store=ones 64)in Value. exact Value.
Qed.
Theorem actual_amount:
 TE.vtyp 59261%num(ActualFlatEdgeView.view_types view)=Fuint 6 /\
 Store.acc 59261%num store=cat(zeros 3)(low 3(Store.acc 59270%num store)).
Proof.
 have N:=equation 59269%num (@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 59270%num))ltac:(member).
 have[WireType Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 change(TE.vtyp 59269%num(ActualFlatEdgeView.view_types view)=Fuint 3)in WireType.
 change(Store.acc 59269%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(extract 2 0(Store.acc 59270%num store)))in Value.
 have Extract word:extract 2 0 word=low 3 word.
 { symmetry. exact(@low_as_extract 3 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Value;last reflexivity.
 have Width:size(Store.acc 59269%num store)=3 by rewrite Value size_low.
 have NS:=equation 59261%num (@Eprim_unop VarOrder.T(Ushl 3)(@Eref VarOrder.T 59269%num))ltac:(member).
 have[SType SValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NS Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in SType,SValue. rewrite WireType in SType,SValue.
 change(Store.acc 59261%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 6)(cat(zeros 3)(Store.acc 59269%num store)))in SValue.
 have SW:size(cat(zeros 3)(Store.acc 59269%num store))=6 by rewrite size_cat size_zeros Width.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 6 _ SW)Value in SValue.
 split;[exact SType|exact SValue].
Qed.
Theorem actual_leaf:
 Store.acc 59253%num store=read_shift(Store.acc 59270%num store)(Store.acc 53066%num store).
Proof.
 have[RawType RawWidth]:=actual_raw.
 have[AmountType Amount]:=actual_amount.
 have NShift:=equation 59260%num (@Eprim_binop VarOrder.T Bdshr(@Eref VarOrder.T 53066%num)(@Eref VarOrder.T 59261%num))ltac:(member).
 have[_ Shift]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NShift Logic.eq_refl.
 rewrite value_binary in Shift. cbn[LoFirrtl.type_of_fexpr]in Shift.
 rewrite RawType AmountType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Shift. cbn[LoFirrtl.ebinop_op]in Shift.
 have ShiftWidth:size(shrB(to_nat(Store.acc 59261%num store))(Store.acc 53066%num store))=64 by rewrite size_shrB RawWidth.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ ShiftWidth)in Shift.
 have WShift:size(Store.acc 59260%num store)=64 by rewrite Shift;exact ShiftWidth.
 have MaskType:TE.vtyp 59259%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 have DataType:TE.vtyp 59260%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 have NAnd:=equation 59256%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 59260%num)(@Eref VarOrder.T 59259%num))ltac:(member).
 have[_ And]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NAnd Logic.eq_refl.
 rewrite value_binary in And. cbn[LoFirrtl.type_of_fexpr]in And.
 rewrite DataType MaskType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in And. cbn[LoFirrtl.ebinop_op]in And.
 rewrite ?maxnn ?subnn ?zext0 actual_mask in And.
 have Keep:=andB1(Store.acc 59260%num store). rewrite WShift in Keep.
 rewrite Keep(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ WShift)in And.
 have E1:=extract64 59254%num 59256%num ltac:(member).
 have E0:=extract64 59252%num 59254%num ltac:(member).
 have NAlias:=equation 59253%num (@Eref VarOrder.T 59252%num)ltac:(member).
 have[_ Alias]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NAlias Logic.eq_refl.
 have SourceType:TE.vtyp 59252%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typ.
 cbn[LoFirrtl.type_of_fexpr]in Alias. rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Alias.
 rewrite Alias E0 E1 And Shift Amount !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(read_shift_size _ _ RawWidth).
Qed.
End Actual.
Print Assumptions actual_leaf.
End RefLoadDouble.
