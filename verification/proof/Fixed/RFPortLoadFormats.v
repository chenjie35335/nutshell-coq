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
From NutFixed Require Import RFPortLoadBindings RFPortDivUnsignedWord.
Lemma typed_node_value_width choices phase path te store sink body width :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body ->
 TE.vtyp sink te = Fuint width -> size (Store.acc sink store) = width.
Proof.
 move=> [NodeType [word [Value Sink]]] Typ.
 rewrite Sink -NodeType Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact (size_low _ _).
Qed.
Print Assumptions typed_node_value_width.
Module LoadSignExtensionDirectCone.


Lemma concrete n padding word:size word=n.+1 ->
 cat word(if is_zero(extract 0 0(extract n n word))then zeros padding else ones padding)=sext padding word.
Proof.
 move=>Width.
 have Sign:=extract_msb word. rewrite Width !subn1 in Sign.
 change(extract n n word=[::msb word])in Sign.
 rewrite Sign /sext.
 case:(msb word);cbn[extract low high is_zero zeros ones copy];reflexivity.
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.fit TE.vtyp.
Theorem value choices phase path te store input signid bitid maskid sink n padding:
 TE.vtyp input te=Fuint n.+1 ->size(Store.acc input store)=n.+1 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store signid(@Eprim_unop VarOrder.T(Uextr n n)(@Eref VarOrder.T input)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store bitid(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T signid)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store maskid(@Emux VarOrder.T(@Eref VarOrder.T bitid)(@Econst VarOrder.T(Fuint padding)(ones padding))(@Econst VarOrder.T(Fuint padding)(zeros padding))) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T maskid)(@Eref VarOrder.T input)) ->
 TE.vtyp sink te=Fuint(padding+n.+1) /\Store.acc sink store=sext padding(Store.acc input store).
Proof.
 move=>IT Width E1 E2 E3 E4.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E1(Logic.eq_refl true).
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E2(Logic.eq_refl true).
 have[T3 V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E3(Logic.eq_refl true).
 have[T4 V4]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E4(Logic.eq_refl true).
 cbn[LoFirrtl.type_of_fexpr]in T1,T2,T3.
 rewrite maxnn in T3.
 change(Store.acc signid store=firrtl.LoCircuit.LoCircuit.fit(Fuint(n-n+1))(extract n n(Store.acc input store)))in V1.
 rewrite subnn in V1.
 rewrite(Word32SignExtensionDirectCone.fit_extract 1 n n _ ltac:(by rewrite subnn))in V1.
 change(Store.acc bitid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc signid store)))in V2.
 rewrite(Word32SignExtensionDirectCone.fit_extract 1 0 0 _ Logic.eq_refl)in V2.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V3. cbn[LoFirrtl.type_of_fexpr]in V3.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_ones size_zeros in V3.
 have IfNeg:forall(b:bool)(x y:bits),(if ~~b then x else y)=(if b then y else x) by move=>[]x y;reflexivity.
 rewrite !maxnn !subnn !zext0 IfNeg in V3.
 rewrite Nat.max_id !subnn !zext0 in V3.
 change(Store.acc maskid store=firrtl.LoCircuit.LoCircuit.fit(Fuint padding)(if is_zero(Store.acc bitid store)then zeros padding else ones padding))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4.
 rewrite IT T3 in T4,V4. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint(padding+n.+1))(cat(Store.acc input store)(Store.acc maskid store)))in V4.
 have MaskFit:forall b,firrtl.LoCircuit.LoCircuit.fit(Fuint padding)(if b then zeros padding else ones padding)=if b then zeros padding else ones padding.
 { move=>b. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. destruct b;[apply size_zeros|apply size_ones]. }
 rewrite MaskFit in V3.
 split;first exact T4.
 rewrite V4 V3 V2 V1(concrete n padding _ Width).
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_sext Width addnC.
Qed.
Print Assumptions value.
End LoadSignExtensionDirectCone.
Module DUTLoadSignedFormats.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)DUTLoadResultRouteBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)store sink expr.
Proof. move=>Member. exact(ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member)). Qed.
Theorem signed8:Store.acc 80558%num store=sext 56(low 8(Store.acc 80561%num store)).
Proof.
 have NI:=equation 80572%num (@Eprim_unop VarOrder.T(Uextr 7 0)(@Eref VarOrder.T 80561%num))ltac:(member).
 have[IT IV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 80572%num(ActualFlatEdgeView.view_types view)=Fuint 8)in IT.
 have Width:=typed_node_value_width choices phase[::](ActualFlatEdgeView.view_types view)store 80572%num _ 8 NI IT.
 have N1:=equation 80575%num (@Eprim_unop VarOrder.T(Uextr 7 7)(@Eref VarOrder.T 80572%num))ltac:(member).
 have N2:=equation 80574%num (@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 80575%num))ltac:(member).
 have N3:=equation 80573%num (@Emux VarOrder.T(@Eref VarOrder.T 80574%num)(@Econst VarOrder.T(Fuint 56)(ones 56))(@Econst VarOrder.T(Fuint 56)(zeros 56)))ltac:(member).
 have N4:=equation 80558%num (@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 80573%num)(@Eref VarOrder.T 80572%num))ltac:(member).
 have[_ Value]:=LoadSignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)store 80572%num 80575%num 80574%num 80573%num 80558%num 7 56 IT Width N1 N2 N3 N4.
 change(Store.acc 80572%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 8)(extract 7 0(Store.acc 80561%num store)))in IV.
 have Extract word:extract 7 0 word=low 8 word.
 { symmetry. exact(@low_as_extract 8 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in IV;last reflexivity.
 by rewrite Value IV.
Qed.
Theorem signed16:Store.acc 80556%num store=sext 48(low 16(Store.acc 80561%num store)).
Proof.
 have NI:=equation 80568%num (@Eprim_unop VarOrder.T(Uextr 15 0)(@Eref VarOrder.T 80561%num))ltac:(member).
 have[IT IV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 80568%num(ActualFlatEdgeView.view_types view)=Fuint 16)in IT.
 have Width:=typed_node_value_width choices phase[::](ActualFlatEdgeView.view_types view)store 80568%num _ 16 NI IT.
 have N1:=equation 80571%num (@Eprim_unop VarOrder.T(Uextr 15 15)(@Eref VarOrder.T 80568%num))ltac:(member).
 have N2:=equation 80570%num (@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 80571%num))ltac:(member).
 have N3:=equation 80569%num (@Emux VarOrder.T(@Eref VarOrder.T 80570%num)(@Econst VarOrder.T(Fuint 48)(ones 48))(@Econst VarOrder.T(Fuint 48)(zeros 48)))ltac:(member).
 have N4:=equation 80556%num (@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 80569%num)(@Eref VarOrder.T 80568%num))ltac:(member).
 have[_ Value]:=LoadSignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)store 80568%num 80571%num 80570%num 80569%num 80556%num 15 48 IT Width N1 N2 N3 N4.
 change(Store.acc 80568%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 16)(extract 15 0(Store.acc 80561%num store)))in IV.
 have Extract word:extract 15 0 word=low 16 word.
 { symmetry. exact(@low_as_extract 16 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in IV;last reflexivity.
 by rewrite Value IV.
Qed.
Theorem signed32:Store.acc 80554%num store=sext 32(low 32(Store.acc 80561%num store)).
Proof.
 have NI:=equation 80564%num (@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 80561%num))ltac:(member).
 have[IT IV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 80564%num(ActualFlatEdgeView.view_types view)=Fuint 32)in IT.
 have Width:=typed_node_value_width choices phase[::](ActualFlatEdgeView.view_types view)store 80564%num _ 32 NI IT.
 have N1:=equation 80567%num (@Eprim_unop VarOrder.T(Uextr 31 31)(@Eref VarOrder.T 80564%num))ltac:(member).
 have N2:=equation 80566%num (@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 80567%num))ltac:(member).
 have N3:=equation 80565%num (@Emux VarOrder.T(@Eref VarOrder.T 80566%num)(@Econst VarOrder.T(Fuint 32)(ones 32))(@Econst VarOrder.T(Fuint 32)(zeros 32)))ltac:(member).
 have N4:=equation 80554%num (@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 80565%num)(@Eref VarOrder.T 80564%num))ltac:(member).
 have[_ Value]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)store 80564%num 80567%num 80566%num 80565%num 80554%num IT Width N1 N2 N3 N4.
 unfold Word32SignExtensionFacts.Word32SignExtensionFacts.calculate in Value.
 have LowInput:low 32(Store.acc 80564%num store)=Store.acc 80564%num store.
 { rewrite -Width. exact(low_size _). }
 rewrite LowInput in Value.
 change(Store.acc 80564%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 80561%num store)))in IV.
 have Extract word:extract 31 0 word=low 32 word.
 { symmetry. exact(@low_as_extract 32 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in IV;last reflexivity.
 by rewrite Value IV.
Qed.
End Actual.
Print Assumptions signed8.
Print Assumptions signed16.
Print Assumptions signed32.
End DUTLoadSignedFormats.
Module DUTLoadUnsignedFormats.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)DUTLoadResultRouteBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)store sink expr.
Proof. move=>Member. exact(ActualFlatEdgeView.view_nodes view _ _ (DUTLoadResultRouteBindings.member_pending _ Member)). Qed.
Theorem unsigned8:Store.acc 80552%num store=zext 56(low 8(Store.acc 80561%num store)).
Proof.
 have NI:=equation 80563%num (@Eprim_unop VarOrder.T(Uextr 7 0)(@Eref VarOrder.T 80561%num))ltac:(member).
 have[IT IV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 80563%num(ActualFlatEdgeView.view_types view)=Fuint 8)in IT.
 change(Store.acc 80563%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 8)(extract 7 0(Store.acc 80561%num store)))in IV.
 have Extract word:extract 7 0 word=low 8 word.
 { symmetry. exact(@low_as_extract 8 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in IV;last reflexivity.
 have N:=equation 80552%num (@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 56)(zeros 56))(@Eref VarOrder.T 80563%num))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite IT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref size_zeros subnn zext0 in Value.
 change(Store.acc 80552%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 56(Store.acc 80563%num store)))in Value.
 rewrite Value IV. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_zext size_low.
Qed.
Theorem unsigned16:Store.acc 80550%num store=zext 48(low 16(Store.acc 80561%num store)).
Proof.
 have NI:=equation 80562%num (@Eprim_unop VarOrder.T(Uextr 15 0)(@Eref VarOrder.T 80561%num))ltac:(member).
 have[IT IV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 80562%num(ActualFlatEdgeView.view_types view)=Fuint 16)in IT.
 change(Store.acc 80562%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 16)(extract 15 0(Store.acc 80561%num store)))in IV.
 have Extract word:extract 15 0 word=low 16 word.
 { symmetry. exact(@low_as_extract 16 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in IV;last reflexivity.
 have N:=equation 80550%num (@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 48)(zeros 48))(@Eref VarOrder.T 80562%num))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite IT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref size_zeros subnn zext0 in Value.
 change(Store.acc 80550%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 48(Store.acc 80562%num store)))in Value.
 rewrite Value IV. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_zext size_low.
Qed.
Theorem unsigned32:Store.acc 80548%num store=zext 32(low 32(Store.acc 80561%num store)).
Proof.
 have NI:=equation 80560%num (@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 80561%num))ltac:(member).
 have[IT IV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 80560%num(ActualFlatEdgeView.view_types view)=Fuint 32)in IT.
 change(Store.acc 80560%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 80561%num store)))in IV.
 have Extract word:extract 31 0 word=low 32 word.
 { symmetry. exact(@low_as_extract 32 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in IV;last reflexivity.
 have N:=equation 80548%num (@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 32)(zeros 32))(@Eref VarOrder.T 80560%num))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite IT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref size_zeros subnn zext0 in Value.
 change(Store.acc 80548%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(Store.acc 80560%num store)))in Value.
 rewrite Value IV. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_zext size_low.
Qed.
End Actual.
Print Assumptions unsigned8.
Print Assumptions unsigned16.
Print Assumptions unsigned32.
End DUTLoadUnsignedFormats.
