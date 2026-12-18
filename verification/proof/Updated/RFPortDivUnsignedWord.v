From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutUpdated Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutUpdated Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutUpdated Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
Module Word32SignExtensionCone.


Lemma fit_extract w hi lo word: w=hi-lo+1 -> firrtl.LoCircuit.LoCircuit.fit(Fuint w)(extract hi lo word)=extract hi lo word.
Proof. move=>Width. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract Width. Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.fit TE.vtyp.
Theorem value choices phase path te store input lowid signid bitid maskid sink:
 TE.vtyp input te=Fuint 64 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store lowid(@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T input)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store signid(@Eprim_unop VarOrder.T(Uextr 31 31)(@Eref VarOrder.T lowid)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store bitid(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T signid)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store maskid(@Emux VarOrder.T(@Eref VarOrder.T bitid)(@Econst VarOrder.T(Fuint 32)(ones 32))(@Econst VarOrder.T(Fuint 32)(zeros 32))) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T maskid)(@Eref VarOrder.T lowid)) ->
 TE.vtyp sink te=Fuint 64 /\ Store.acc sink store=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc input store).
Proof.
 move=>IT E0 E1 E2 E3 E4.
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E0(Logic.eq_refl true).
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E1(Logic.eq_refl true).
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E2(Logic.eq_refl true).
 have[T3 V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E3(Logic.eq_refl true).
 have[T4 V4]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E4(Logic.eq_refl true).
 cbn[LoFirrtl.type_of_fexpr]in T0,T1,T2,T3.
 change(Store.acc lowid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc input store)))in V0.
 rewrite(fit_extract 32 31 0 _ Logic.eq_refl) -(@low_as_extract 32 _ (Logic.eq_refl true))in V0.
 change(Store.acc signid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 31 31(Store.acc lowid store)))in V1.
 rewrite(fit_extract 1 31 31 _ Logic.eq_refl)in V1.
 change(Store.acc bitid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc signid store)))in V2.
 rewrite(fit_extract 1 0 0 _ Logic.eq_refl)in V2.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V3. cbn[LoFirrtl.type_of_fexpr]in V3.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !zext0 in V3.
 have IfNeg:forall(b:bool)(x y:bits),(if ~~b then x else y)=(if b then y else x) by move=>[]x y;reflexivity.
 rewrite maxnn IfNeg in V3.
 change(Store.acc maskid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(if is_zero(Store.acc bitid store)then zeros 32 else ones 32))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4.
 rewrite T0 T3 in T4,V4. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(cat(Store.acc lowid store)(Store.acc maskid store)))in V4.
 have MaskFit:forall b,firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(if b then zeros 32 else ones 32)=if b then zeros 32 else ones 32.
 { move=>b. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. destruct b;[apply size_zeros|apply size_ones]. }
 rewrite MaskFit in V3.
 split;first exact T4.
 rewrite V4 V3 V2 V1 V0 Word32SignExtensionFacts.Word32SignExtensionFacts.concrete.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. rewrite /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate size_sext size_low. reflexivity.
Qed.
End Word32SignExtensionCone.
Module Word32SignExtensionDirectCone.


Lemma fit_extract w hi lo word: w=hi-lo+1 -> firrtl.LoCircuit.LoCircuit.fit(Fuint w)(extract hi lo word)=extract hi lo word.
Proof. move=>Width. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract Width. Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.fit TE.vtyp.
Theorem value choices phase path te store input signid bitid maskid sink:
 TE.vtyp input te=Fuint 32 ->size(Store.acc input store)=32 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store signid(@Eprim_unop VarOrder.T(Uextr 31 31)(@Eref VarOrder.T input)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store bitid(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T signid)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store maskid(@Emux VarOrder.T(@Eref VarOrder.T bitid)(@Econst VarOrder.T(Fuint 32)(ones 32))(@Econst VarOrder.T(Fuint 32)(zeros 32))) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T maskid)(@Eref VarOrder.T input)) ->
 TE.vtyp sink te=Fuint 64 /\Store.acc sink store=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc input store).
Proof.
 move=>IT Width E1 E2 E3 E4.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E1(Logic.eq_refl true).
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E2(Logic.eq_refl true).
 have[T3 V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E3(Logic.eq_refl true).
 have[T4 V4]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E4(Logic.eq_refl true).
 cbn[LoFirrtl.type_of_fexpr]in T1,T2,T3.
 change(Store.acc signid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 31 31(Store.acc input store)))in V1.
 rewrite(fit_extract 1 31 31 _ Logic.eq_refl)in V1.
 change(Store.acc bitid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc signid store)))in V2.
 rewrite(fit_extract 1 0 0 _ Logic.eq_refl)in V2.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V3. cbn[LoFirrtl.type_of_fexpr]in V3.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !zext0 in V3.
 have IfNeg:forall(b:bool)(x y:bits),(if ~~b then x else y)=(if b then y else x) by move=>[]x y;reflexivity.
 rewrite maxnn IfNeg in V3.
 change(Store.acc maskid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(if is_zero(Store.acc bitid store)then zeros 32 else ones 32))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4.
 rewrite IT T3 in T4,V4. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(cat(Store.acc input store)(Store.acc maskid store)))in V4.
 have MaskFit:forall b,firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(if b then zeros 32 else ones 32)=if b then zeros 32 else ones 32.
 { move=>b. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. destruct b;[apply size_zeros|apply size_ones]. }
 rewrite MaskFit in V3.
 split;first exact T4.
 rewrite V4 V3 V2 V1.
 have Low:low 32(Store.acc input store)=Store.acc input store by rewrite -Width low_size.
 have Concrete:=Word32SignExtensionFacts.Word32SignExtensionFacts.concrete(Store.acc input store).
 rewrite Low in Concrete. rewrite Concrete. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
 exact(Word32SignExtensionFacts.Word32SignExtensionFacts.width _).
Qed.
End Word32SignExtensionDirectCone.
Module ReferenceDIVUWActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_53807;lo_module_0_stmt_53808;lo_module_0_stmt_53809;lo_module_0_stmt_53810;lo_module_0_stmt_53811;lo_module_0_stmt_53812;lo_module_0_stmt_53813;lo_module_0_stmt_53814;lo_module_0_stmt_53815;lo_module_0_stmt_53816;lo_module_0_stmt_53817;lo_module_0_stmt_53818;lo_module_0_stmt_53820].
Definition positions : seq nat := [::53807;53808;53809;53810;53811;53812;53813;53814;53815;53816;53817;53818;53820].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.

Lemma source_nodes : all RFMultiply.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceDIVUWActualBindings.
Module ReferenceDIVUWActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceDIVUWActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceDIVUWActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceDIVUWActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceDIVUWActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceDIVUWActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceDIVUWActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition core left right:=if low 32 right==zeros 32 then ones 32 else low 32(udivB' (low 32 left)(low 32 right)).
Definition calculate left right:=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(core left right).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 50800%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_53807 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_53808 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_53809 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_53810 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_53811 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_53812 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_53813 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_53814 Logic.eq_refl Logic.eq_refl.
 have E8:=equation view 8 lo_module_0_stmt_53815 Logic.eq_refl Logic.eq_refl.
 have E9:=equation view 9 lo_module_0_stmt_53816 Logic.eq_refl Logic.eq_refl.
 have E10:=equation view 10 lo_module_0_stmt_53817 Logic.eq_refl Logic.eq_refl.
 have E11:=equation view 11 lo_module_0_stmt_53818 Logic.eq_refl Logic.eq_refl.
 have E12:=equation view 12 lo_module_0_stmt_53820 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E7 Logic.eq_refl.
 have[T12 V12]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E12 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 50811%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1.
 change(Store.acc 50809%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50811%num(ActualRegisterLane.lane_store view))))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 50810%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3.
 change(Store.acc 50808%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50810%num(ActualRegisterLane.lane_store view))))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 50805%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(udivB' (Store.acc 50809%num(ActualRegisterLane.lane_store view))(Store.acc 50808%num(ActualRegisterLane.lane_store view))))in V4.
 rewrite LoExpressionFacts.value_binary in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 in T5,V5.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V5.
 have Width:size(Store.acc 50808%num(ActualRegisterLane.lane_store view))=32 by rewrite V3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 50807%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 50808%num(ActualRegisterLane.lane_store view))(zeros 32)))in V5.
 cbn[LoFirrtl.binop_bcmp]in V5. rewrite Width ?size_zeros ?maxnn ?subnn ?zext0 in V5.
 change(Store.acc 50807%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::Store.acc 50808%num(ActualRegisterLane.lane_store view)==zeros 32])in V5.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit] by move=>bit;destruct bit;reflexivity.
 rewrite FitBit in V5.
 cbn[LoFirrtl.type_of_fexpr]in T6.
 change(Store.acc 50806%num(ActualRegisterLane.lane_store view)=ones 32)in V6.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V7. cbn[LoFirrtl.type_of_fexpr]in T7,V7. rewrite T6 T4 in T7,V7.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in V7.
 change(Store.acc 50801%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(if ~~is_zero(Store.acc 50807%num(ActualRegisterLane.lane_store view))then Store.acc 50806%num(ActualRegisterLane.lane_store view)else Store.acc 50805%num(ActualRegisterLane.lane_store view)))in V7.
 have CoreWidth:size(Store.acc 50801%num(ActualRegisterLane.lane_store view))=32 by rewrite V7 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[T11 V11]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)50801%num 50804%num 50803%num 50802%num 50799%num T7 CoreWidth E8 E9 E10 E11.
 cbn[LoFirrtl.type_of_fexpr]in V12. rewrite T11 in V12.
 change(Store.acc 50800%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50799%num(ActualRegisterLane.lane_store view)))in V12.
 rewrite V12 V11 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low Word32SignExtensionFacts.Word32SignExtensionFacts.low64.
 have Core:Store.acc 50801%num(ActualRegisterLane.lane_store view)=core(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
 { rewrite V7 V5 V6 V4 V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
   rewrite -!(@low_as_extract 32 _ Logic.eq_refl) !(low_low _ (Logic.eq_refl true:32<=64)) !low_low /core.
   case Match:(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 32);cbn[is_zero];rewrite ?low_low;reflexivity. all: reflexivity. }
 by rewrite Core.
Qed.
End ReferenceDIVUWActualArithmetic.
Module DIVUW32UnsignedValue.

Theorem calculate_width left right:size(ReferenceDIVUWActualArithmetic.core left right)= 32.
Proof.
 unfold ReferenceDIVUWActualArithmetic.core. case:(low 32 right==zeros 32);[exact(size_ones 32)|exact(size_low 32 _)].
Qed.
Theorem calculate_value left right:(0<to_Zpos(low 32 right))%Z ->
 to_Zpos(ReferenceDIVUWActualArithmetic.core left right)=(to_Zpos(low 32 left)/to_Zpos(low 32 right))%Z.
Proof.
 move=>Positive.
 have Clear:(low 32 right==zeros 32)=false.
 { case E:(low 32 right==zeros 32);last reflexivity.
   have Zero:low 32 right=zeros 32 by apply/eqP;exact E.
   rewrite Zero to_Zpos_zeros in Positive. lia. }
 have Nonzero:~~(low 32 right==zeros(size(low 32 right)))by rewrite size_low Clear.
 have Same:size(low 32 right)=size(low 32 left)by rewrite !size_low.
 have Division:=@to_Zpos_udivB'(low 32 left)(low 32 right)Same Nonzero.
 unfold ReferenceDIVUWActualArithmetic.core. rewrite Clear -to_Zpos_mod_pow2 Division.
 apply Z.mod_small.
 have Nonnegative:=@to_Zpos_ge0(low 32 left).
 have Bound:=to_Zpos_bounded(low 32 left). rewrite size_low in Bound.
 split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[exact Positive|nia]].
Qed.
Theorem total_value left right:
 to_Zpos(ReferenceDIVUWActualArithmetic.core left right)=
 if Z.eqb(to_Zpos(low 32 right))0 then (2^32-1)%Z
 else(to_Zpos(low 32 left)/to_Zpos(low 32 right))%Z.
Proof.
 case Zero:(low 32 right==zeros 32).
 - have Word:low 32 right=zeros 32 by apply/eqP;exact Zero.
   have Value:to_Zpos(low 32 right)=0%Z by rewrite Word to_Zpos_zeros.
   unfold ReferenceDIVUWActualArithmetic.core. rewrite Zero Value Z.eqb_refl to_Zpos_ones. reflexivity.
 - have Nonzero:~~(low 32 right==zeros(size(low 32 right)))by rewrite size_low Zero.
   have Positive:=neq_zeros_to_Zpos_gt0 Nonzero.
   have Clear:(Z.eqb(to_Zpos(low 32 right))0)=false by apply Z.eqb_neq;lia.
   by rewrite Clear(calculate_value _ _ Positive).
Qed.
End DIVUW32UnsignedValue.
Module ReferenceREMUWActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_54061;lo_module_0_stmt_54062;lo_module_0_stmt_54063;lo_module_0_stmt_54064;lo_module_0_stmt_54065;lo_module_0_stmt_54066;lo_module_0_stmt_54067;lo_module_0_stmt_54068;lo_module_0_stmt_54069;lo_module_0_stmt_54070;lo_module_0_stmt_54071;lo_module_0_stmt_54073].
Definition positions : seq nat := [::54061;54062;54063;54064;54065;54066;54067;54068;54069;54070;54071;54073].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.

Lemma source_nodes : all RFMultiply.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceREMUWActualBindings.
Module ReferenceREMUWActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceREMUWActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceREMUWActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceREMUWActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceREMUWActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceREMUWActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceREMUWActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition core left right:=if low 32 right==zeros 32 then low 32 left else low 32(uremB (low 32 left)(low 32 right)).
Definition calculate left right:=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(core left right).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 50540%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_54061 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_54062 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_54063 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_54064 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_54065 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_54066 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_54067 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_54068 Logic.eq_refl Logic.eq_refl.
 have E8:=equation view 8 lo_module_0_stmt_54069 Logic.eq_refl Logic.eq_refl.
 have E9:=equation view 9 lo_module_0_stmt_54070 Logic.eq_refl Logic.eq_refl.
 have E10:=equation view 10 lo_module_0_stmt_54071 Logic.eq_refl Logic.eq_refl.
 have E11:=equation view 11 lo_module_0_stmt_54073 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[FinalType FinalValue]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E11 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 50551%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1.
 change(Store.acc 50546%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50551%num(ActualRegisterLane.lane_store view))))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 50549%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3.
 change(Store.acc 50548%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50549%num(ActualRegisterLane.lane_store view))))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 50545%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(low 32(uremB (Store.acc 50546%num(ActualRegisterLane.lane_store view))(Store.acc 50548%num(ActualRegisterLane.lane_store view)))))in V4.
 rewrite LoExpressionFacts.value_binary in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 in T5,V5.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V5.
 have Width:size(Store.acc 50548%num(ActualRegisterLane.lane_store view))=32 by rewrite V3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 50547%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 50548%num(ActualRegisterLane.lane_store view))(zeros 32)))in V5.
 cbn[LoFirrtl.binop_bcmp]in V5. rewrite Width ?size_zeros ?maxnn ?subnn ?zext0 in V5.
 change(Store.acc 50547%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::Store.acc 50548%num(ActualRegisterLane.lane_store view)==zeros 32])in V5.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit] by move=>bit;destruct bit;reflexivity.
 rewrite FitBit in V5.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T1 T4 in T6,V6.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in V6.
 change(Store.acc 50541%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(if ~~is_zero(Store.acc 50547%num(ActualRegisterLane.lane_store view))then Store.acc 50546%num(ActualRegisterLane.lane_store view)else Store.acc 50545%num(ActualRegisterLane.lane_store view)))in V6.
 have CoreWidth:size(Store.acc 50541%num(ActualRegisterLane.lane_store view))=32 by rewrite V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ExtendedType ExtendedValue]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)50541%num 50544%num 50543%num 50542%num 50539%num T6 CoreWidth E7 E8 E9 E10.
 cbn[LoFirrtl.type_of_fexpr]in FinalValue. rewrite ExtendedType in FinalValue.
 change(Store.acc 50540%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50539%num(ActualRegisterLane.lane_store view)))in FinalValue.
 rewrite FinalValue ExtendedValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low Word32SignExtensionFacts.Word32SignExtensionFacts.low64.
 have Core:Store.acc 50541%num(ActualRegisterLane.lane_store view)=core(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
 { rewrite V6 V5 V4 V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
   rewrite -!(@low_as_extract 32 _ Logic.eq_refl) !(low_low _ (Logic.eq_refl true:32<=64)) !low_low /core.
   case Match:(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 32);cbn[is_zero];rewrite ?low_low;reflexivity. all: reflexivity. }
 by rewrite Core.
Qed.
End ReferenceREMUWActualArithmetic.
Module REMUW32UnsignedValue.

Theorem calculate_width left right:size(ReferenceREMUWActualArithmetic.core left right)= 32.
Proof. unfold ReferenceREMUWActualArithmetic.core. case:(low 32 right==zeros 32);exact(size_low 32 _). Qed.
Theorem calculate_nonzero_value left right:(0<to_Zpos(low 32 right))%Z ->
 to_Zpos(ReferenceREMUWActualArithmetic.core left right)=(to_Zpos(low 32 left)mod to_Zpos(low 32 right))%Z.
Proof.
 move=>Positive.
 have Clear:(low 32 right==zeros 32)=false.
 { case E:(low 32 right==zeros 32);last reflexivity.
   have Zero:low 32 right=zeros 32 by apply/eqP;exact E.
   rewrite Zero to_Zpos_zeros in Positive. lia. }
 have Nonzero:~~(low 32 right==zeros(size(low 32 right)))by rewrite size_low Clear.
 have Same:size(low 32 right)=size(low 32 left)by rewrite !size_low.
 have Modulo:=@to_Zpos_uremB'(low 32 left)(low 32 right)Same Nonzero.
 unfold ReferenceREMUWActualArithmetic.core. rewrite Clear -to_Zpos_mod_pow2 Modulo.
 apply Z.mod_small.
 have Bounds:=Z.mod_pos_bound(to_Zpos(low 32 left))(to_Zpos(low 32 right))Positive.
 have DivisorBound:=to_Zpos_bounded(low 32 right). rewrite size_low in DivisorBound. lia.
Qed.
Theorem calculate_value left right:
 to_Zpos(ReferenceREMUWActualArithmetic.core left right)=
 if Z.eqb(to_Zpos(low 32 right))0 then to_Zpos(low 32 left)
 else(to_Zpos(low 32 left)mod to_Zpos(low 32 right))%Z.
Proof.
 case Zero:(low 32 right==zeros 32).
 - have Word:low 32 right=zeros 32 by apply/eqP;exact Zero.
   have Value:to_Zpos(low 32 right)=0%Z by rewrite Word to_Zpos_zeros.
   unfold ReferenceREMUWActualArithmetic.core. by rewrite Zero Value Z.eqb_refl.
 - have Nonzero:~~(low 32 right==zeros(size(low 32 right)))by rewrite size_low Zero.
   have Positive:=neq_zeros_to_Zpos_gt0 Nonzero.
   have Clear:(Z.eqb(to_Zpos(low 32 right))0)=false by apply Z.eqb_neq;lia.
   by rewrite Clear(calculate_nonzero_value _ _ Positive).
Qed.
End REMUW32UnsignedValue.
Module UnsignedWordResultAgreement.



Theorem quotient word left right:
 to_Zpos word=(if Z.eqb(to_Zpos(low 32 right))0 then 2^64-1
 else to_Zpos(low 32 left)/to_Zpos(low 32 right))%Z ->
 NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word=ReferenceDIVUWActualArithmetic.calculate left right.
Proof.
 move=>Value.
 have Low:low 32 word=ReferenceDIVUWActualArithmetic.core left right.
 { apply to_Zpos_inj_ss;first by rewrite size_low(DIVUW32UnsignedValue.calculate_width left right).
   rewrite -to_Zpos_mod_pow2 Value(DIVUW32UnsignedValue.total_value left right).
   case Zero:(Z.eqb(to_Zpos(low 32 right))0).
   - vm_compute. reflexivity.
   - apply Z.mod_small.
     have Nonzero:to_Zpos(low 32 right)<>0%Z by apply Z.eqb_neq;exact Zero.
     have A:=@to_Zpos_ge0(low 32 left).
     have B:=@to_Zpos_ge0(low 32 right).
     have Bound:=to_Zpos_bounded(low 32 left). rewrite size_low in Bound.
     split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[lia|nia]]. }
 unfold ReferenceDIVUWActualArithmetic.calculate,NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate. rewrite Low.
 have Width:=DIVUW32UnsignedValue.calculate_width left right.
 have Keep:low 32(ReferenceDIVUWActualArithmetic.core left right)=ReferenceDIVUWActualArithmetic.core left right by rewrite -{1}Width low_size.
 by rewrite Keep.
Qed.
Theorem remainder word left right:
 to_Zpos word=(if Z.eqb(to_Zpos(low 32 right))0 then to_Zpos(low 32 left)
 else to_Zpos(low 32 left)mod to_Zpos(low 32 right))%Z ->
 NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word=ReferenceREMUWActualArithmetic.calculate left right.
Proof.
 move=>Value.
 have Low:low 32 word=ReferenceREMUWActualArithmetic.core left right.
 { apply to_Zpos_inj_ss;first by rewrite size_low(REMUW32UnsignedValue.calculate_width left right).
   rewrite -to_Zpos_mod_pow2 Value(REMUW32UnsignedValue.calculate_value left right).
   apply Z.mod_small.
   case Zero:(Z.eqb(to_Zpos(low 32 right))0).
   - have A:=@to_Zpos_ge0(low 32 left).
     have Bound:=to_Zpos_bounded(low 32 left). rewrite size_low in Bound. lia.
   - have Nonzero:to_Zpos(low 32 right)<>0%Z by apply Z.eqb_neq;exact Zero.
     have B:=@to_Zpos_ge0(low 32 right).
     have Bounds:=Z.mod_pos_bound(to_Zpos(low 32 left))(to_Zpos(low 32 right))ltac:(lia).
     have Bound:=to_Zpos_bounded(low 32 right). rewrite size_low in Bound. lia. }
 unfold ReferenceREMUWActualArithmetic.calculate,NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate. rewrite Low.
 have Width:=REMUW32UnsignedValue.calculate_width left right.
 have Keep:low 32(ReferenceREMUWActualArithmetic.core left right)=ReferenceREMUWActualArithmetic.core left right by rewrite -{1}Width low_size.
 by rewrite Keep.
Qed.
End UnsignedWordResultAgreement.
Module MDUWordResultBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19115;lo_module_0_stmt_19116;lo_module_0_stmt_19117;lo_module_0_stmt_19118;lo_module_0_stmt_19119].
Definition positions : seq nat := [::19115;19116;19117;19118;19119].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.

Lemma source_nodes : all RFMultiply.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End MDUWordResultBindings.
Module MDUWordResult.




Ltac member:=apply MDUWordResultBindings.pending;cbn[MDUWordResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.type64;cbn[DUTMULResultBindings.targets64 List.In];tauto.
Theorem actual_word_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79629%num(ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 79628%num(ActualRegisterLane.lane_store view)).
Proof.
 apply(proj2(Word32SignExtensionCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)79628%num 79631%num 79634%num 79633%num 79632%num 79629%num ltac:(wide)
 (ActualFlatEdgeView.view_nodes view 79631%num _ ltac:(member))(ActualFlatEdgeView.view_nodes view 79634%num _ ltac:(member))(ActualFlatEdgeView.view_nodes view 79633%num _ ltac:(member))(ActualFlatEdgeView.view_nodes view 79632%num _ ltac:(member))(ActualFlatEdgeView.view_nodes view 79629%num _ ltac:(member)))).
Qed.
Theorem selected_word {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79630%num(ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 76379%num(ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 79628%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have Mux:=DUTMULResult.mux64 view 79609%num 79630%num 79629%num 79628%num true ltac:(cbn[DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)Selected.
 have Typ:=DUTMULResultTypes.field_type view 76379%num(Fuint 64)ltac:(cbn[DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=ActualRegisterLane.lane_reference_connection view 76379%num 79609%num 64 ltac:(apply DUTMULResultBindings.pending;cbn[DUTMULResultBindings.statements List.In];tauto)Typ.
 rewrite Out Mux ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent actual_word_value.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
 rewrite /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate size_sext size_low. reflexivity.
Qed.
End MDUWordResult.
Module DUTUnsignedWordControl.




Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem selected_word tag:
 List.In tag[::13;15] ->
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 76379%num(ActualRegisterLane.lane_store view)=
 Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 79628%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Function. apply MDUWordResult.selected_word.
 destruct Member as [E|[E|E]]; [subst tag|subst tag|contradiction];
 [exact (DUTDivideControl.control_value view 13 79630%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto) Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.word List.In];tauto))|exact (DUTDivideControl.control_value view 15 79630%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto) Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.word List.In];tauto))].
Qed.
End Actual.
End DUTUnsignedWordControl.
Module DUTUnsignedWordSelectedResult.








Ltac member:=cbn[DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.type64;cbn[DUTMULResultBindings.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem unword_remainder {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 15 ->
 Store.acc 79628%num(ActualRegisterLane.lane_store view)=extract 127 64(Store.acc 79640%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have Div:=DUTDivideControl.control_value view 15 79585%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields List.In];tauto).
 have Rem:=DUTDivideControl.control_value view 15 79639%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.remainder List.In];tauto).
 have ED:=DUTMULResult.mux64 view 79628%num 79585%num 79636%num 79635%num true ltac:(member)ltac:(wide)ltac:(wide)Div.
 have ER:=DUTMULResult.mux64 view 79636%num 79639%num 79638%num 79637%num true ltac:(member)ltac:(wide)ltac:(wide)Rem.
 have[_ High]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79638%num(@Eprim_unop VarOrder.T(Uextr 127 64)(@Eref VarOrder.T 79640%num))ltac:(apply DUTMULResultBindings.pending;member))Logic.eq_refl.
 change(Store.acc 79638%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 79640%num(ActualRegisterLane.lane_store view))))in High.
 rewrite ED ER High !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (size_extract 127 64 _)).
Qed.
End DUTUnsignedWordSelectedResult.
Module RFDivideUnsignedWord.
Import RFDividerHistory.
Inductive kind := DIVUW | REMUW.
Definition output (k:kind) := match k with DIVUW=>50800%num|REMUW=>50540%num end.
Definition tag k := match k with DIVUW=>13|REMUW=>15 end.
Definition sign k := match k with DIVUW=>79706%num|REMUW=>79708%num end.
Definition conditions k s d past :=
 Store.acc (sign k) d=[::false] /\
 exists start,timed (to_Zpos(low 32(Store.acc 30773%num s))) (to_Zpos(low 32(Store.acc 50550%num s))) start 64%Z d past.
Definition accepts := RFMDU.accepts output tag conditions.
Theorem checked : RFJoint.proved accepts.
Proof.
 apply (RFMDU.checked output tag conditions).
 move=> choices initial xs states older p0 old0 i0 p1 old1 i1 states1 d r k Log Op [Sign [start Steps]].
 have [Q R]:= actual _ _ _ _ _ _ _ _ _ Log Steps.
 destruct k;cbn [output sign tag] in Sign,Op |- *.

 - rewrite (ReferenceDIVUWActualArithmetic.actual_value r) (DUTUnsignedWordControl.selected_word d 13 ltac:(by left) Op)
      (DUTDivideZeroResult.unword_quotient d 13 ltac:(cbn[DUTDivideControl.quotient_tags List.In];tauto) Op)
      (DUTDividerOutputFacts.raw_quotient d Sign).
   symmetry. apply UnsignedWordResultAgreement.quotient. exact Q.
 - rewrite (ReferenceREMUWActualArithmetic.actual_value r) (DUTUnsignedWordControl.selected_word d 15 ltac:(right;by left) Op)
      (DUTUnsignedWordSelectedResult.unword_remainder d Op)
      (DUTDividerUnsignedRemainder.raw_remainder d Sign).
   symmetry. apply UnsignedWordResultAgreement.remainder. exact R.
Qed.

Definition rules := RFJoint.union RFDivideUnsigned.rules accepts.
Lemma verified : RFJoint.proved rules.
Proof. exact (RFJoint.combine _ _ RFDivideUnsigned.verified checked). Qed.
Definition supported choices samples result :=
 forall e, List.In e lanes -> RFJoint.obligation rules e choices samples result.
Theorem generated_nonzero_gprs choices samples result :
 generated_lo_run choices samples = Some result ->
 supported choices samples result ->
 RFIMC.nonzero_gprs choices samples result.
Proof. exact (RFJointAssertions.all_registers rules verified choices samples result). Qed.
End RFDivideUnsignedWord.
Print Assumptions RFDivideUnsignedWord.generated_nonzero_gprs.
