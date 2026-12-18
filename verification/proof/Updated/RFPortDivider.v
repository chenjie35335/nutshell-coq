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
Module RFDivTypes.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(79704%num,Fuint 64);(79710%num,Fuint 129);(79702%num,Fuint 65);(79700%num,Fuint 6);(79712%num,Fuint 3)].
Lemma initial_types : all DUTALUBitwise64WireTypes.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [DUTALUBitwise64WireTypes.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
End RFDivTypes.
Module DUTRawRegisterIndexSemantics.
Lemma extract_node choices phase path te store sink source hi lo :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Eprim_unop VarOrder.T (Uextr hi lo) (@Eref VarOrder.T source)) ->
 Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint (hi-lo+1)) (extract hi lo (Store.acc source store)).
Proof.
 intro Equation. have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 exact Value.
Qed.
End DUTRawRegisterIndexSemantics.
Module MDUDividerDatapathBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18647;lo_module_0_stmt_18648;lo_module_0_stmt_18995;lo_module_0_stmt_18997;lo_module_0_stmt_18998;lo_module_0_stmt_18999;lo_module_0_stmt_19000;lo_module_0_stmt_19001;lo_module_0_stmt_19002;lo_module_0_stmt_19003;lo_module_0_stmt_19023;lo_module_0_stmt_19025;lo_module_0_stmt_19026;lo_module_0_stmt_19028;lo_module_0_stmt_19029;lo_module_0_stmt_19030;lo_module_0_stmt_19035].
Definition positions : seq nat := [::18647;18648;18995;18997;18998;18999;19000;19001;19002;19003;19023;19025;19026;19028;19029;19030;19035].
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
End MDUDividerDatapathBindings.
Module MDUDividerDatapathActual.




Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply MDUDividerDatapathBindings.pending;cbn[MDUDividerDatapathBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equation sink body:
 List.In(@Snode VarOrder.T sink body)MDUDividerDatapathBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)sink body.
Proof. move=>Member. exact(ActualFlatEdgeView.view_nodes view _ _(MDUDividerDatapathBindings.pending _ Member)). Qed.
Lemma extract_value sink source hi lo:
 List.In(@Snode VarOrder.T sink(@Eprim_unop VarOrder.T(Uextr hi lo)(@Eref VarOrder.T source)))MDUDividerDatapathBindings.statements ->
 Store.acc sink(ActualRegisterLane.lane_store view)=extract hi lo(Store.acc source(ActualRegisterLane.lane_store view)).
Proof.
 move=>Member.
 have Value:=DUTRawRegisterIndexSemantics.extract_node choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)sink source hi lo(equation sink _ Member).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(size_extract hi lo(Store.acc source(ActualRegisterLane.lane_store view)))low_size in Value. exact Value.
Qed.
Theorem shift_parts:
 Store.acc 79724%num(ActualRegisterLane.lane_store view)=extract 128 64(Store.acc 79710%num(ActualRegisterLane.lane_store view)) /\
 Store.acc 79721%num(ActualRegisterLane.lane_store view)=extract 63 0(Store.acc 79710%num(ActualRegisterLane.lane_store view)).
Proof. split;apply extract_value;cbn[MDUDividerDatapathBindings.statements List.In];tauto. Qed.
Theorem remainder_slice:
 Store.acc 79718%num(ActualRegisterLane.lane_store view)=extract 128 65(Store.acc 79710%num(ActualRegisterLane.lane_store view)).
Proof.
 have Value:=extract_value 79718%num 79724%num 64 1 ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto).
 rewrite Value(proj1 shift_parts).
 have Keep:low 65(extract 128 64(Store.acc 79710%num(ActualRegisterLane.lane_store view)))=extract 128 64(Store.acc 79710%num(ActualRegisterLane.lane_store view)).
 { have Width:size(extract 128 64(Store.acc 79710%num(ActualRegisterLane.lane_store view)))=65 by exact(size_extract _ _ _).
   rewrite -{1}Width low_size. reflexivity. }
 change(high 64(low 65(extract 128 64(Store.acc 79710%num(ActualRegisterLane.lane_store view))))=high 64(low 129(Store.acc 79710%num(ActualRegisterLane.lane_store view)))).
 rewrite Keep /extract (high_high _ (Logic.eq_refl true:64<=65)). reflexivity.
Qed.
End Actual.
End MDUDividerDatapathActual.
Module MDUDividerComputeActual.





Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma divisor_type:TE.vtyp 79704%num(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. apply RFDivTypes.field_type. by left. Qed.
Theorem enough_value:
 size(Store.acc 79704%num(ActualRegisterLane.lane_store view))= 64 ->
 Store.acc 79748%num(ActualRegisterLane.lane_store view)=
 [::leB(zext 1(Store.acc 79704%num(ActualRegisterLane.lane_store view)))(Store.acc 79724%num(ActualRegisterLane.lane_store view))].
Proof.
 move=>DivisorWidth.
 have[HighType _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79724%num(@Eprim_unop VarOrder.T(Uextr 128 64)(@Eref VarOrder.T 79710%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 79724%num(ActualFlatEdgeView.view_types view)=Fuint 65)in HighType.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79748%num(@Eprim_binop VarOrder.T(Bcomp Bgeq)(@Eref VarOrder.T 79724%num)(@Eref VarOrder.T 79704%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite HighType divisor_type !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 have HighWidth:size(Store.acc 79724%num(ActualRegisterLane.lane_store view))= 65 by rewrite(proj1(MDUDividerDatapathActual.shift_parts view))size_extract.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]in Value.
 rewrite HighWidth DivisorWidth !zext0 in Value.
 change(Store.acc 79748%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::leB(zext 1(Store.acc 79704%num(ActualRegisterLane.lane_store view)))(Store.acc 79724%num(ActualRegisterLane.lane_store view))])in Value.
 have Fit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit]by move=>bit;destruct bit;reflexivity.
 by rewrite Fit in Value.
Qed.
End Actual.
End MDUDividerComputeActual.
Module MDUDividerSubtractActual.






Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma high_type:TE.vtyp 79724%num(ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 have[Typ _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79724%num(@Eprim_unop VarOrder.T(Uextr 128 64)(@Eref VarOrder.T 79710%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 exact Typ.
Qed.
Theorem difference_value:
 TE.vtyp 79753%num(ActualFlatEdgeView.view_types view)=Fuint 66 /\
 Store.acc 79753%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 66)
 (LoFirrtl.subB_ext(Store.acc 79724%num(ActualRegisterLane.lane_store view))(Store.acc 79704%num(ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79753%num(@Eprim_binop VarOrder.T Bsub(@Eref VarOrder.T 79724%num)(@Eref VarOrder.T 79704%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite high_type(MDUDividerComputeActual.divisor_type view)in Typ,Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact(conj Typ Value).
Qed.
Theorem tail_value:
 TE.vtyp 79752%num(ActualFlatEdgeView.view_types view)=Fuint 65 /\
 Store.acc 79752%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(low 65(Store.acc 79753%num(ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79752%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 79753%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ,Value. rewrite(proj1 difference_value)in Typ,Value.
 change(Store.acc 79752%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(low(size(Store.acc 79753%num(ActualRegisterLane.lane_store view))-1)(Store.acc 79753%num(ActualRegisterLane.lane_store view))))in Value.
 have Width:size(Store.acc 79753%num(ActualRegisterLane.lane_store view))= 66 by rewrite(proj2 difference_value)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite Width in Value. exact(conj Typ Value).
Qed.
Theorem difference_low:
 low 64(Store.acc 79752%num(ActualRegisterLane.lane_store view))=
 low 64(LoFirrtl.subB_ext(Store.acc 79724%num(ActualRegisterLane.lane_store view))(Store.acc 79704%num(ActualRegisterLane.lane_store view))).
Proof.
 rewrite(proj2 tail_value)(proj2 difference_value)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 by rewrite !(low_low _ (Logic.eq_refl true:64<=65))(low_low _ (Logic.eq_refl true:64<=66)).
Qed.
Theorem selected_low:
 low 64(Store.acc 79751%num(ActualRegisterLane.lane_store view))=
 low 64(if is_zero(Store.acc 79748%num(ActualRegisterLane.lane_store view))then Store.acc 79724%num(ActualRegisterLane.lane_store view)
 else LoFirrtl.subB_ext(Store.acc 79724%num(ActualRegisterLane.lane_store view))(Store.acc 79704%num(ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79751%num(@Emux VarOrder.T(@Eref VarOrder.T 79748%num)(@Eref VarOrder.T 79752%num)(@Eref VarOrder.T 79724%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(proj1 tail_value)high_type !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc 79751%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (if ~~is_zero(Store.acc 79748%num(ActualRegisterLane.lane_store view))then zext 0(Store.acc 79752%num(ActualRegisterLane.lane_store view))else zext 0(Store.acc 79724%num(ActualRegisterLane.lane_store view))))in Value.
 rewrite !zext0 in Value.
 rewrite Value NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:64<=65)).
 case(is_zero(Store.acc 79748%num(ActualRegisterLane.lane_store view)));first reflexivity. exact difference_low.
Qed.
Theorem remainder_low:
 Store.acc 79750%num(ActualRegisterLane.lane_store view)=
 low 64(if is_zero(Store.acc 79748%num(ActualRegisterLane.lane_store view))then Store.acc 79724%num(ActualRegisterLane.lane_store view)
 else LoFirrtl.subB_ext(Store.acc 79724%num(ActualRegisterLane.lane_store view))(Store.acc 79704%num(ActualRegisterLane.lane_store view))).
Proof.
 rewrite(MDUDividerDatapathActual.extract_value view 79750%num 79751%num 63 0 ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto)).
 have Extract:forall word,extract 63 0 word=low 64 word.
 { move=>word. change(high 64(low 64 word)=low 64 word).
   rewrite -{1}(size_low 64 word)high_size. reflexivity. }
 rewrite Extract. exact selected_low.
Qed.
Theorem concat_value:
 TE.vtyp 79749%num(ActualFlatEdgeView.view_types view)=Fuint 128 /\
 Store.acc 79749%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)
 (Store.acc 79721%num(ActualRegisterLane.lane_store view)++Store.acc 79750%num(ActualRegisterLane.lane_store view)).
Proof.
 have[LowType _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79721%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 79710%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 have[ReducedType _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79750%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 79751%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 79721%num(ActualFlatEdgeView.view_types view)=Fuint 64)in LowType.
 change(TE.vtyp 79750%num(ActualFlatEdgeView.view_types view)=Fuint 64)in ReducedType.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79749%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 79750%num)(@Eref VarOrder.T 79721%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite LowType ReducedType in Typ,Value. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact(conj Typ Value).
Qed.
Theorem raw_compute_value:
 Store.acc 79743%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)
 (Store.acc 79748%num(ActualRegisterLane.lane_store view)++Store.acc 79749%num(ActualRegisterLane.lane_store view)).
Proof.
 have[GuardType _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79748%num(@Eprim_binop VarOrder.T(Bcomp Bgeq)(@Eref VarOrder.T 79724%num)(@Eref VarOrder.T 79704%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 79748%num(ActualFlatEdgeView.view_types view)=Fuint 1)in GuardType.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79743%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 79749%num)(@Eref VarOrder.T 79748%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite GuardType(proj1 concat_value)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
End Actual.
Theorem history_compute_word {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states):
 size(Store.acc 79704%num(lane_store view))=64 ->
 Store.acc 79743%num(ActualRegisterLane.lane_store view)=
 MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word 64
 (Store.acc 79724%num(ActualRegisterLane.lane_store view))(Store.acc 79721%num(ActualRegisterLane.lane_store view))
 (zext 1(Store.acc 79704%num(ActualRegisterLane.lane_store view))).
Proof.
 move=>DivisorWidth.
 have HighWidth:size(Store.acc 79724%num(ActualRegisterLane.lane_store view))= 65 by rewrite(proj1(MDUDividerDatapathActual.shift_parts view))size_extract.
 have LowWidth:size(Store.acc 79721%num(ActualRegisterLane.lane_store view))= 64 by rewrite(proj2(MDUDividerDatapathActual.shift_parts view))size_extract.
 have ReducedWidth:size(Store.acc 79750%num(ActualRegisterLane.lane_store view))= 64 by rewrite(remainder_low view)size_low.
 have ConcatWidth:size(Store.acc 79721%num(ActualRegisterLane.lane_store view)++Store.acc 79750%num(ActualRegisterLane.lane_store view))= 128 by rewrite size_cat LowWidth ReducedWidth.
 rewrite(raw_compute_value view)(proj2(concat_value view))(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 128 _ ConcatWidth)
 (MDUDividerComputeActual.enough_value view DivisorWidth)(remainder_low view)
 (MDUDividerComputeActual.enough_value view DivisorWidth).
 unfold MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word,
 MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.reduced_word.
 case(leB(zext 1(Store.acc 79704%num(ActualRegisterLane.lane_store view)))(Store.acc 79724%num(ActualRegisterLane.lane_store view))).
 - change(LoCircuit.LoCircuit.fit(Fuint 129)([::true]++Store.acc 79721%num(ActualRegisterLane.lane_store view)++low 64(LoFirrtl.subB_ext(Store.acc 79724%num(ActualRegisterLane.lane_store view))(Store.acc 79704%num(ActualRegisterLane.lane_store view))))=
 [::true]++Store.acc 79721%num(ActualRegisterLane.lane_store view)++low 64(subB(Store.acc 79724%num(ActualRegisterLane.lane_store view))(zext 1(Store.acc 79704%num(ActualRegisterLane.lane_store view))))).
   rewrite(MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.extended_low_subtract _ _ HighWidth DivisorWidth).
   apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_cat LowWidth size_low.
 - change(LoCircuit.LoCircuit.fit(Fuint 129)([::false]++Store.acc 79721%num(ActualRegisterLane.lane_store view)++low 64(Store.acc 79724%num(ActualRegisterLane.lane_store view)))=
 [::false]++Store.acc 79721%num(ActualRegisterLane.lane_store view)++low 64(Store.acc 79724%num(ActualRegisterLane.lane_store view))).
   apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_cat LowWidth size_low.
Qed.
End MDUDividerSubtractActual.
Module MDUDividerPackedObservation.





Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma high_width:size(Store.acc 79724%num(ActualRegisterLane.lane_store view))= 65.
Proof. by rewrite(proj1(MDUDividerDatapathActual.shift_parts view))size_extract. Qed.
Lemma low_width:size(Store.acc 79721%num(ActualRegisterLane.lane_store view))= 64.
Proof. by rewrite(proj2(MDUDividerDatapathActual.shift_parts view))size_extract. Qed.
Theorem remainder_value:
 to_Zpos(Store.acc 79718%num(ActualRegisterLane.lane_store view))=(to_Zpos(Store.acc 79724%num(ActualRegisterLane.lane_store view))/2)%Z.
Proof.
 have Rem:=MDUDividerDatapathActual.extract_value view 79718%num 79724%num 64 1 ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto).
 change(Store.acc 79718%num(ActualRegisterLane.lane_store view)=high 64(low 65(Store.acc 79724%num(ActualRegisterLane.lane_store view))))in Rem.
 have Keep:low 65(Store.acc 79724%num(ActualRegisterLane.lane_store view))=Store.acc 79724%num(ActualRegisterLane.lane_store view).
 { by rewrite -{1}high_width low_size. }
 rewrite Keep in Rem.
 have Divide:=@to_Zpos_div_pow2(Store.acc 79724%num(ActualRegisterLane.lane_store view))1.
 rewrite high_width in Divide.
 change((to_Zpos(Store.acc 79724%num(ActualRegisterLane.lane_store view))/2)%Z=to_Zpos(high 64(Store.acc 79724%num(ActualRegisterLane.lane_store view))))in Divide.
 rewrite Rem. exact(Logic.eq_sym Divide).
Qed.
End Actual.
Theorem actual_parts {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states):
 size(Store.acc 79710%num(lane_store view))= 129 ->
 to_Zpos(Store.acc 79724%num(ActualRegisterLane.lane_store view))=(to_Zpos(Store.acc 79710%num(ActualRegisterLane.lane_store view))/MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.radix)%Z /\
 to_Zpos(Store.acc 79721%num(ActualRegisterLane.lane_store view))=(to_Zpos(Store.acc 79710%num(ActualRegisterLane.lane_store view))mod MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.radix)%Z /\
 to_Zpos(Store.acc 79710%num(ActualRegisterLane.lane_store view))=
 (to_Zpos(Store.acc 79724%num(ActualRegisterLane.lane_store view))*MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.radix+to_Zpos(Store.acc 79721%num(ActualRegisterLane.lane_store view)))%Z.
Proof.
 move=>Width.
 have Keep:low 129(Store.acc 79710%num(ActualRegisterLane.lane_store view))=Store.acc 79710%num(ActualRegisterLane.lane_store view).
 { by rewrite -{1}Width low_size. }
 have High:Store.acc 79724%num(ActualRegisterLane.lane_store view)=high 65(Store.acc 79710%num(ActualRegisterLane.lane_store view)).
 { rewrite(proj1(MDUDividerDatapathActual.shift_parts view)). change(high 65(low 129(Store.acc 79710%num(ActualRegisterLane.lane_store view)))=high 65(Store.acc 79710%num(ActualRegisterLane.lane_store view))). by rewrite Keep. }
 have Low:Store.acc 79721%num(ActualRegisterLane.lane_store view)=low 64(Store.acc 79710%num(ActualRegisterLane.lane_store view)).
 { rewrite(proj2(MDUDividerDatapathActual.shift_parts view)). exact(Logic.eq_sym(@low_as_extract 64 _ Logic.eq_refl)). }
 have Divide:=@to_Zpos_div_pow2(Store.acc 79710%num(ActualRegisterLane.lane_store view))64.
 rewrite Width in Divide.
 have Modulo:=@to_Zpos_mod_pow2(Store.acc 79710%num(ActualRegisterLane.lane_store view))64.
 have Split:=@to_Zpos_low_high(Store.acc 79710%num(ActualRegisterLane.lane_store view))64 65 ltac:(by rewrite Width).
 split.
 - rewrite High. exact(Logic.eq_sym Divide).
 - split.
   + rewrite Low. exact(Logic.eq_sym Modulo).
   + rewrite High Low. exact(Logic.eq_trans Split(Z.add_comm _ _)).
Qed.
End MDUDividerPackedObservation.
Module MDUDividerRegister44507.
Definition dp:=take 18646 lo_module_0_stmts.
Definition ds:=drop 18647 lo_module_0_stmts.
Definition cp:=take 19037 lo_module_0_stmts.
Definition cs:=drop 19038 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 79710%num (Fuint 129) 79597%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18646=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18646<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 19037=@Sfcnct VarOrder.T 79710%num(@Eref VarOrder.T 79709%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:19037<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 79710%num(@Eref VarOrder.T 79709%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:79710%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 79710%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 79710%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 79710%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 79710%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79710%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 129)(Store.acc 79709%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 79710%num (Fuint 129) 79597%num dp ds cp cs 79709%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 79710%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 129)(Store.acc 79709%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 79710%num (Fuint 129) 79597%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUDividerRegister44507.
Module MDUDividerShiftDriverBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19011;lo_module_0_stmt_19014;lo_module_0_stmt_19019;lo_module_0_stmt_19022].
Definition positions:seq nat:=[::19011;19014;19019;19022].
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
End MDUDividerShiftDriverBindings.
Module MDUDividerShiftDriver.






Definition fields:seq(VarOrder.T*fgtyp):=[::(79710%num,Fuint 129);(79702%num,Fuint 65);(79700%num,Fuint 6)].
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id typ:List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.view_types view)=typ.
Proof. move=>Member. apply RFDivTypes.field_type. right. cbn [fields List.In] in Member. cbn [List.In]. tauto. Qed.
Lemma compute_type:TE.vtyp 79743%num(ActualFlatEdgeView.view_types view)=Fuint 129.
Proof.
 have[GT _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79748%num(@Eprim_binop VarOrder.T(Bcomp Bgeq)(@Eref VarOrder.T 79724%num)(@Eref VarOrder.T 79704%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 79748%num(ActualFlatEdgeView.view_types view)=Fuint 1)in GT.
 have[Typ _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79743%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 79749%num)(@Eref VarOrder.T 79748%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite GT(proj1(MDUDividerSubtractActual.concat_value view))in Typ. exact Typ.
Qed.
Lemma shifted_type:TE.vtyp 79738%num(ActualFlatEdgeView.view_types view)=Fuint 128.
Proof.
 have Left:=field_type 79702%num(Fuint 65)ltac:(cbn[fields List.In];tauto).
 have Right:=field_type 79700%num(Fuint 6)ltac:(cbn[fields List.In];tauto).
 have[Typ _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79738%num(@Eprim_binop VarOrder.T Bdshl(@Eref VarOrder.T 79702%num)(@Eref VarOrder.T 79700%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite Left Right in Typ. exact Typ.
Qed.
Lemma mux_value sink guard lhs rhs left_width right_width flag:
 TE.vtyp lhs(ActualFlatEdgeView.view_types view)=Fuint left_width ->
 TE.vtyp rhs(ActualFlatEdgeView.view_types view)=Fuint right_width ->
 Store.acc guard(ActualRegisterLane.lane_store view)=[::flag] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)))MDUDividerShiftDriverBindings.statements ->
 TE.vtyp sink(ActualFlatEdgeView.view_types view)=Fuint(maxn left_width right_width) /\
 Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint(maxn left_width right_width))
 (if flag then zext(Nat.max left_width right_width-left_width)(Store.acc lhs(ActualRegisterLane.lane_store view))
 else zext(Nat.max left_width right_width-right_width)(Store.acc rhs(ActualRegisterLane.lane_store view))).
Proof.
 move=>LT RT Guard Member.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ActualFlatEdgeView.view_nodes view _ _(MDUDividerShiftDriverBindings.pending _ Member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite LT RT in Typ,Value. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard in Value.
 destruct flag;exact(conj Typ Value).
Qed.
Theorem compute_driver:
 Store.acc 79730%num (lane_store view)=[::false] ->
 Store.acc 79735%num (lane_store view)=[::false] ->
 Store.acc 79741%num (lane_store view)=[::true] ->
 Store.acc 79726%num (lane_store view)=[::false] ->
 Store.acc 79709%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(Store.acc 79743%num(ActualRegisterLane.lane_store view)).
Proof.
 move=> G1 G2 G3 New.
 have Held:=field_type 79710%num(Fuint 129)ltac:(cbn[fields List.In];tauto).
 have[T1 V1]:=mux_value 79737%num 79741%num 79743%num 79710%num 129 129 true compute_type Held G3 ltac:(cbn[MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T2 V2]:=mux_value 79729%num 79735%num 79738%num 79737%num 128 129 false shifted_type T1 G2 ltac:(cbn[MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T3 V3]:=mux_value 79725%num 79730%num 79710%num 79729%num 129 129 false Held T2 G1 ltac:(cbn[MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T4 V4]:=mux_value 79709%num 79726%num 79710%num 79725%num 129 129 false Held T3 New ltac:(cbn[MDUDividerShiftDriverBindings.statements List.In];tauto).
 change(Store.acc 79737%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 79743%num(ActualRegisterLane.lane_store view))))in V1.
 change(Store.acc 79729%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 79737%num(ActualRegisterLane.lane_store view))))in V2.
 change(Store.acc 79725%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 79729%num(ActualRegisterLane.lane_store view))))in V3.
 change(Store.acc 79709%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 79725%num(ActualRegisterLane.lane_store view))))in V4.
 by rewrite V4 V3 V2 V1 !zext0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem shift_driver:
 Store.acc 79730%num (lane_store view)=[::false] ->
 Store.acc 79735%num (lane_store view)=[::true] ->
 Store.acc 79741%num (lane_store view)=[::false] ->
 Store.acc 79726%num (lane_store view)=[::false] ->
 Store.acc 79709%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 1(Store.acc 79738%num(ActualRegisterLane.lane_store view))).
Proof.
 move=> G1 G2 G3 New.
 have Held:=field_type 79710%num(Fuint 129)ltac:(cbn[fields List.In];tauto).
 have[T1 V1]:=mux_value 79737%num 79741%num 79743%num 79710%num 129 129 false compute_type Held G3 ltac:(cbn[MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T2 V2]:=mux_value 79729%num 79735%num 79738%num 79737%num 128 129 true shifted_type T1 G2 ltac:(cbn[MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T3 V3]:=mux_value 79725%num 79730%num 79710%num 79729%num 129 129 false Held T2 G1 ltac:(cbn[MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T4 V4]:=mux_value 79709%num 79726%num 79710%num 79725%num 129 129 false Held T3 New ltac:(cbn[MDUDividerShiftDriverBindings.statements List.In];tauto).
 change(Store.acc 79729%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 1(Store.acc 79738%num(ActualRegisterLane.lane_store view))))in V2.
 change(Store.acc 79725%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 79729%num(ActualRegisterLane.lane_store view))))in V3.
 change(Store.acc 79709%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 79725%num(ActualRegisterLane.lane_store view))))in V4.
 by rewrite V4 V3 V2 !zext0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
End MDUDividerShiftDriver.
Module RFDivide.
Module M := MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.
Module ZM := MDUDividerZeroPackedMath.MDUDividerZeroPackedMath.
Definition controls (compute:bool) (store:Store.t):Prop :=
 Store.acc 79730%num store=[::false] /\ Store.acc 79735%num store=[::~~ compute] /\
 Store.acc 79741%num store=[::compute] /\ Store.acc 79726%num store=[::false].
Definition packed store := to_Zpos(Store.acc 79710%num store).
Definition counter store := Z.of_nat(to_nat(Store.acc 79700%num store)).
Definition wide store := size(Store.acc 79710%num store)= 129.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Section Edge.
Context {choices p0 p1 older i0 s0 i1 s1}
 (before:edge_view choices p0 older i0 s0)
 (after:edge_view choices p1 s0 i1 s1).
Theorem shifted_value {phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79738%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)
 (MDUDividerShiftMath.MDUDividerShiftMath.shifted(Store.acc 79702%num(ActualRegisterLane.lane_store view))(Store.acc 79700%num(ActualRegisterLane.lane_store view))).
Proof.
 have Left:=MDUDividerShiftDriver.field_type view 79702%num(Fuint 65)ltac:(cbn[MDUDividerShiftDriver.fields List.In];tauto).
 have Right:=MDUDividerShiftDriver.field_type view 79700%num(Fuint 6)ltac:(cbn[MDUDividerShiftDriver.fields List.In];tauto).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerDatapathActual.equation view 79738%num(@Eprim_binop VarOrder.T Bdshl(@Eref VarOrder.T 79702%num)(@Eref VarOrder.T 79700%num))ltac:(cbn[MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
Theorem compute_transition :
 controls true (lane_store before) -> size(Store.acc 79704%num(lane_store before))=64 ->
 Store.acc 79710%num(ActualRegisterLane.lane_store after)=MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word 64
 (Store.acc 79724%num(ActualRegisterLane.lane_store before))(Store.acc 79721%num(ActualRegisterLane.lane_store before))
 (zext 1(Store.acc 79704%num(ActualRegisterLane.lane_store before))).
Proof.
 move=>[G1 [G2 [G3 New]]] Width.
 rewrite(MDUDividerRegister44507.actual_current choices _ _ _ _ _ _ _ before after)
 (MDUDividerShiftDriver.compute_driver before G1 G2 G3 New)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent
 (MDUDividerSubtractActual.history_compute_word before Width).
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
 have LowWidth:size(Store.acc 79721%num(ActualRegisterLane.lane_store before))= 64 by rewrite(proj2(MDUDividerDatapathActual.shift_parts before))size_extract.
 by rewrite /MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word /MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.reduced_word size_cat size_cat LowWidth size_low.
Qed.
Theorem shift_transition :
 controls false (lane_store before) -> size(Store.acc 79702%num(lane_store before))=65 ->
 size(Store.acc 79700%num(lane_store before))=6 ->
 to_Zpos(Store.acc 79710%num(ActualRegisterLane.lane_store after))=
 (to_Zpos(Store.acc 79702%num(ActualRegisterLane.lane_store before))*
 2^Z.of_nat(to_nat(Store.acc 79700%num(ActualRegisterLane.lane_store before))))%Z.
Proof.
 move=>[G1 [G2 [G3 New]]] Dividend Counter.
 rewrite(MDUDividerRegister44507.actual_current choices _ _ _ _ _ _ _ before after)
 (MDUDividerShiftDriver.shift_driver before G1 G2 G3 New)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(shifted_value before).
 exact (MDUDividerShiftMath.MDUDividerShiftMath.initialized_value _ _ Dividend Counter).
Qed.
Lemma next_width : wide (lane_store after).
Proof. unfold wide. by rewrite (MDUDividerRegister44507.actual_current choices _ _ _ _ _ _ _ before after) P.fit_uint_low size_low. Qed.
Theorem compute_value (b:Z) :
 controls true (lane_store before) -> wide (lane_store before) ->
 size(Store.acc 79704%num(lane_store before))=64 ->
 to_Zpos(Store.acc 79704%num(lane_store before))=b ->
 (0<b<M.radix)%Z ->
 (0<=packed (lane_store before)<2*M.radix*b)%Z ->
 packed (lane_store after)=M.next_packed b (packed (lane_store before)).
Proof.
 move=>State Width BWidth BM BBound PackedBound.
 unfold packed in PackedBound |- *.
 have[HighValue[LowValue Packed]]:=MDUDividerPackedObservation.actual_parts before Width.
 have HighBound:(to_Zpos(Store.acc 79724%num(ActualRegisterLane.lane_store before))<2*b)%Z.
 { rewrite HighValue. apply Z.div_lt_upper_bound;[exact M.radix_positive|nia]. }
 have Equal:size(Store.acc 79724%num(ActualRegisterLane.lane_store before))=size(zext 1(Store.acc 79704%num(ActualRegisterLane.lane_store before))).
 { by rewrite(MDUDividerPackedObservation.high_width before)size_zext BWidth. }
 have LowWidth:=MDUDividerPackedObservation.low_width before.
 have DivisorValue:to_Zpos(zext 1(Store.acc 79704%num(ActualRegisterLane.lane_store before)))=b by rewrite to_Zpos_zext BM.
 have DivisorBound:(0<to_Zpos(zext 1(Store.acc 79704%num(ActualRegisterLane.lane_store before)))<=2^Z.of_nat 64)%Z.
 { rewrite DivisorValue. exact (conj (proj1 BBound) (Z.lt_le_incl _ _ (proj2 BBound))). }
 have TrialBound:(to_Zpos(Store.acc 79724%num(ActualRegisterLane.lane_store before))<2*to_Zpos(zext 1(Store.acc 79704%num(ActualRegisterLane.lane_store before))))%Z by rewrite DivisorValue.
 have Compare:=to_Zpos_leB_eqn(Logic.eq_sym Equal).
 rewrite(compute_transition State BWidth).
 rewrite(MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_value 64 _ _ _ Equal LowWidth DivisorBound TrialBound)Compare DivisorValue.
 change((2*(to_Zpos(Store.acc 79724%num(ActualRegisterLane.lane_store before))*M.radix+to_Zpos(Store.acc 79721%num(ActualRegisterLane.lane_store before)))-
 (2*M.radix*b-1)*(if(b<=?to_Zpos(Store.acc 79724%num(ActualRegisterLane.lane_store before)))%Z then 1 else 0))%Z=
 M.next_packed(b)(to_Zpos(Store.acc 79710%num(ActualRegisterLane.lane_store before)))).
 rewrite -Packed HighValue. reflexivity.
Qed.
Lemma compute_zero_value high low_word:
 size high= 65 ->size low_word= 64 ->(to_Zpos high<M.radix)%Z ->
 to_Zpos(MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word 64 high low_word(zeros 65))=
 (2*(to_Zpos high*M.radix+to_Zpos low_word)+1)%Z.
Proof.
 move=>HighWidth LowWidth HighBound.
 have Same:size(zeros 65)=size high by rewrite size_zeros HighWidth.
 have Compare:=to_Zpos_leB_eqn Same.
 have Enough:leB(zeros 65)high=true.
 { rewrite Compare to_Zpos_zeros. apply Z.leb_le. exact(@to_Zpos_ge0 high). }
 have Sub:subB high(zeros 65)=high by rewrite -HighWidth subB0.
 unfold MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word,MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.reduced_word. rewrite Enough Sub.
 have LowValue:to_Zpos(low 64 high)=to_Zpos high.
 { rewrite -to_Zpos_mod_pow2. apply Z.mod_small. split;[exact(@to_Zpos_ge0 high)|exact HighBound]. }
 rewrite to_Zpos_cat to_Zpos_cat LowWidth LowValue.
 change((1+(to_Zpos low_word+to_Zpos high*M.radix)*2)%Z=(2*(to_Zpos high*M.radix+to_Zpos low_word)+1)%Z). ring.
Qed.
Theorem zero_value :
 controls true (lane_store before) -> wide (lane_store before) ->
 Store.acc 79704%num(lane_store before)=zeros 64 ->
 (0<=packed (lane_store before)<M.radix*M.radix)%Z ->
 packed (lane_store after)=(2*packed (lane_store before)+1)%Z.
Proof.
 move=> State Width DivisorZero Bound. unfold packed in Bound |- *.
 have BW:size(Store.acc 79704%num(lane_store before))=64 by rewrite DivisorZero size_zeros.
 have[HighValue[LowValue Packed]]:=MDUDividerPackedObservation.actual_parts before Width.
 have HighBound:(to_Zpos(Store.acc 79724%num(ActualRegisterLane.lane_store before))<M.radix)%Z.
 { rewrite HighValue. apply Z.div_lt_upper_bound;[exact M.radix_positive|exact(proj2 Bound)]. }
 rewrite(compute_transition State BW)DivisorZero.
 change(to_Zpos(MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word 64(Store.acc 79724%num(ActualRegisterLane.lane_store before))(Store.acc 79721%num(ActualRegisterLane.lane_store before))(zeros 65))=(2*to_Zpos(Store.acc 79710%num(ActualRegisterLane.lane_store before))+1)%Z).
 rewrite(compute_zero_value _ _ (MDUDividerPackedObservation.high_width before)(MDUDividerPackedObservation.low_width before)HighBound)-Packed. reflexivity.
Qed.
End Edge.
End RFDivide.
Module RFDividerHistory.
Import RFDivide.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Section Number.
Variables a b start : Z.
Definition initial_operand s :=
 controls false s /\ size (Store.acc 79702%num s)=65 /\ size (Store.acc 79700%num s)=6 /\
 to_Zpos (Store.acc 79702%num s)=(2*a)%Z /\ counter s=start /\
 (0<=a<M.radix)%Z /\ (0<=start<=63)%Z /\
 (if Z.eqb b 0 then start=0%Z else
 (0<b<M.radix /\ 0<=(2*a*2^start)/M.radix<2*b)%Z).
Definition compute_operand s :=
 controls true s /\ (if Z.eqb b 0 then Store.acc 79704%num s=zeros 64
 else (size (Store.acc 79704%num s)=64 /\ to_Zpos (Store.acc 79704%num s)=b /\ (0<b<M.radix)%Z)).
(* Stores are newest first. Every step uses a consecutive edge of the actual log. *)
Inductive timed : Z -> Store.t -> seq Store.t -> Prop :=
 | begin_shift before after past : initial_operand before -> timed start after (before::past)
 | compute n before after past : timed n before past -> compute_operand before ->
   (n<64)%Z -> timed (n+1)%Z after (before::past).
Definition valid n s :=
 if Z.eqb b 0 then ZM.invariant a n (packed s)
 else exists q,M.invariant a b start n (packed s) q.
Lemma preserved choices initial n s past :
 timed n s past -> forall xs states, logged choices initial xs states (s::past) ->
 wide s /\ valid n s.
Proof.
 move=> Steps. induction Steps as [before after past Setup|n before after past Steps IH Source More];
 move=> xs states Log;
 have [p [prev [i [v [Past [Current _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;
 have [p0 [prev0 [i0 [u [Older [Prior _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Past.
 - subst after. subst before. split; first exact (next_width u v).
   destruct Setup as [G [W [S [A [C [Bound [Count H]]]]]]].
   unfold valid,packed. rewrite (shift_transition u v G W S) A.
   unfold counter in C. rewrite C.
   case E:(Z.eqb b 0); rewrite E in H.
   + rewrite H Z.pow_0_r Z.mul_1_r. exact (ZM.initialize _ Bound).
   + exists 0%Z. exact (M.initialize a b start (proj1 Bound) (proj1 (proj1 H)) Count (proj2 H)).
 - have [Width Inv]:=IH _ _ Past.
   subst after. subst before. split; first exact (next_width u v).
   destruct Source as [G H].
   unfold valid in Inv |- *. case E:(Z.eqb b 0); rewrite E in Inv,H.
   + rewrite (zero_value u v G Width H (ZM.precompute_bound _ _ _ Inv More)).
     exact (ZM.advance _ _ _ Inv More).
   + destruct H as [W [B Bound]]. destruct Inv as [q Inv].
     rewrite (compute_value u v b G Width W B Bound (M.packed_bounds _ _ _ _ _ _ Inv)).
     eexists. exact (M.advance _ _ _ _ _ _ Inv More).
Qed.
Definition quotient := (if Z.eqb b 0 then M.radix-1 else a/b)%Z.
Definition remainder := (if Z.eqb b 0 then a else a mod b)%Z.
Theorem actual choices initial xs states s past :
 logged choices initial xs states (s::past) -> timed 64%Z s past ->
 to_Zpos(Store.acc 79721%num s)=quotient /\ to_Zpos(Store.acc 79718%num s)=remainder.
Proof.
 move=> Log Steps.
 have [Width Inv]:=preserved choices initial _ _ _ Steps _ _ Log.
 have [p [prev [i [v [Past [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst s.
 have [High [Low _]]:= MDUDividerPackedObservation.actual_parts v Width.
 rewrite Low (MDUDividerPackedObservation.remainder_value v) High.
 unfold quotient,remainder,valid in *. case E:(Z.eqb b 0);rewrite E in Inv.
 - exact (ZM.finish _ _ Inv).
 - destruct Inv as [q Inv]. have [Q [R L]]:=M.finish _ _ _ _ _ Inv. exact (conj (eq_trans L Q) R).
Qed.
End Number.
End RFDividerHistory.
Print Assumptions RFDividerHistory.actual.
