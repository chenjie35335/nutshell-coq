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
From NutProof Require Import ImmediateExtensionSemantics DUTImmediatePayloadFormats.
Module CLUIBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_48403;lo_module_0_stmt_48404;lo_module_0_stmt_48405;lo_module_0_stmt_48406;lo_module_0_stmt_48407;lo_module_0_stmt_48408;lo_module_0_stmt_48409;lo_module_0_stmt_48410;lo_module_0_stmt_48411;lo_module_0_stmt_48412;lo_module_0_stmt_48413;lo_module_0_stmt_48414;lo_module_0_stmt_48415;lo_module_0_stmt_48416;lo_module_0_stmt_48417;lo_module_0_stmt_48418;lo_module_0_stmt_48420].
Definition positions:seq nat:=[::48403;48404;48405;48406;48407;48408;48409;48410;48411;48412;48413;48414;48415;48416;48417;48418;48420].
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
Print Assumptions pending.

Lemma source_nodes : all RFMultiply.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End CLUIBindings.
Module CLUIEquations.
Local Opaque lo_module_0_stmts CLUIBindings.statements TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equation position sink body :
 nth (@Sskip VarOrder.T) CLUIBindings.statements position = @Snode VarOrder.T sink body ->
 position < size CLUIBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
 (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) sink body.
Proof.
 move=>Same Valid.
 have Member:=nth_list_member _ (@Sskip VarOrder.T) CLUIBindings.statements position Valid.
 rewrite Same in Member.
 exact(ActualFlatEdgeView.view_nodes view _ _ (CLUIBindings.pending _ Member)).
Qed.
Lemma reference_value position sink source width :
 nth (@Sskip VarOrder.T) CLUIBindings.statements position = @Snode VarOrder.T sink (@Eref VarOrder.T source) ->
 position < size CLUIBindings.statements ->
 TE.vtyp source(ActualFlatEdgeView.view_types view)=Fuint width ->
 Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source(ActualRegisterLane.lane_store view)).
Proof.
 move=>Same Valid SourceType.
 have Eq:=equation position sink _ Same Valid.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Eq (erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
End Actual.
Print Assumptions equation.
Print Assumptions reference_value.
End CLUIEquations.
Module CLUIExtract.
Lemma actual_extract {choices phase previous inputs states}(view:edge_view choices phase previous inputs states) sink source hi lo pos :
 nth (@Sskip VarOrder.T) CLUIBindings.statements pos = @Snode VarOrder.T sink (@Eprim_unop VarOrder.T (Uextr hi lo) (@Eref VarOrder.T source)) ->
 pos < size CLUIBindings.statements ->
 Store.acc sink(lane_store view)=extract hi lo(Store.acc source(lane_store view)).
Proof. move=>Same Bound. exact(proj2(ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ sink source hi lo (CLUIEquations.equation view pos sink _ Same Bound))). Qed.
End CLUIExtract.
Module ReferenceCLUIImmediatePayload.
Local Opaque lo_module_0_stmts C.type_env C.pending C.reg_ids TE.vtyp CLUIBindings.statements.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_typed_immediate:
 TE.vtyp 55969%num(ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc 55969%num(ActualRegisterLane.lane_store view)=sext 46(cat(nseq 12 false)(cat(extract 6 2(Store.acc 19145%num(ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 19145%num(ActualRegisterLane.lane_store view))))).

Proof.
 have [T26593 E26593]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 55981%num 19145%num 12 12 (CLUIEquations.equation view  0 55981%num _ (erefl _)(erefl true)).
 have W26593:size(Store.acc 55981%num(ActualRegisterLane.lane_store view))= 1 by rewrite E26593 size_extract.
 have [T26592 E26592]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 55980%num 19145%num 6 6 (CLUIEquations.equation view  1 55980%num _ (erefl _)(erefl true)).
 have W26592:size(Store.acc 55980%num(ActualRegisterLane.lane_store view))= 1 by rewrite E26592 size_extract.
 have [T26590 E26590]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 55978%num 19145%num 5 5 (CLUIEquations.equation view  2 55978%num _ (erefl _)(erefl true)).
 have W26590:size(Store.acc 55978%num(ActualRegisterLane.lane_store view))= 1 by rewrite E26590 size_extract.
 have [T26597 E26597]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 55985%num 19145%num 4 4 (CLUIEquations.equation view  3 55985%num _ (erefl _)(erefl true)).
 have W26597:size(Store.acc 55985%num(ActualRegisterLane.lane_store view))= 1 by rewrite E26597 size_extract.
 have [T26596 E26596]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 55984%num 19145%num 3 3 (CLUIEquations.equation view  4 55984%num _ (erefl _)(erefl true)).
 have W26596:size(Store.acc 55984%num(ActualRegisterLane.lane_store view))= 1 by rewrite E26596 size_extract.
 have [T26594 E26594]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 55982%num 19145%num 2 2 (CLUIEquations.equation view  5 55982%num _ (erefl _)(erefl true)).
 have W26594:size(Store.acc 55982%num(ActualRegisterLane.lane_store view))= 1 by rewrite E26594 size_extract.
 have [T26591 E26591]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 55979%num (@Eref VarOrder.T 55981%num)(@Eref VarOrder.T 55980%num)1 1 _ _ (erefl true)(erefl true)T26593 T26592 (erefl _)(erefl _)W26593 W26592(CLUIEquations.equation view  8 55979%num _ (erefl _)(erefl true)).
 have W26591:size(Store.acc 55979%num(ActualRegisterLane.lane_store view))= 2 by rewrite E26591 size_cat W26592 W26593.
 have [T26589 E26589]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 55977%num (@Eref VarOrder.T 55979%num)(@Eref VarOrder.T 55978%num)2 1 _ _ (erefl true)(erefl true)T26591 T26590 (erefl _)(erefl _)W26591 W26590(CLUIEquations.equation view  9 55977%num _ (erefl _)(erefl true)).
 have W26589:size(Store.acc 55977%num(ActualRegisterLane.lane_store view))= 3 by rewrite E26589 size_cat W26590 W26591.
 have [T26595 E26595]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 55983%num (@Eref VarOrder.T 55985%num)(@Eref VarOrder.T 55984%num)1 1 _ _ (erefl true)(erefl true)T26597 T26596 (erefl _)(erefl _)W26597 W26596(CLUIEquations.equation view  6 55983%num _ (erefl _)(erefl true)).
 have W26595:size(Store.acc 55983%num(ActualRegisterLane.lane_store view))= 2 by rewrite E26595 size_cat W26596 W26597.
 have [T26588 E26588]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 55976%num (@Eref VarOrder.T 55983%num)(@Eref VarOrder.T 55982%num)2 1 _ _ (erefl true)(erefl true)T26595 T26594 (erefl _)(erefl _)W26595 W26594(CLUIEquations.equation view  7 55976%num _ (erefl _)(erefl true)).
 have W26588:size(Store.acc 55976%num(ActualRegisterLane.lane_store view))= 3 by rewrite E26588 size_cat W26594 W26595.
 have [T26587 E26587]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 55975%num (@Eref VarOrder.T 55977%num)(@Eref VarOrder.T 55976%num)3 3 _ _ (erefl true)(erefl true)T26589 T26588 (erefl _)(erefl _)W26589 W26588(CLUIEquations.equation view  10 55975%num _ (erefl _)(erefl true)).
 have W26587:size(Store.acc 55975%num(ActualRegisterLane.lane_store view))= 6 by rewrite E26587 size_cat W26588 W26589.
 have Literal:LoCircuit.LoCircuit.value(@Econst VarOrder.T(Fuint 12)(nseq 12 false))(ActualRegisterLane.lane_store view)(ActualFlatEdgeView.view_types view)=nseq 12 false.
 { by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_nseq subnn zext0. }
 have[T26583 E26583]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 55971%num (@Eref VarOrder.T 55975%num)(@Econst VarOrder.T(Fuint 12)(nseq 12 false))6 12 _ (nseq 12 false) Logic.eq_refl Logic.eq_refl T26587 Logic.eq_refl Logic.eq_refl Literal W26587(size_nseq _ _)(CLUIEquations.equation view 11 55971%num _ Logic.eq_refl Logic.eq_refl).
 have W26583:size(Store.acc 55971%num(ActualRegisterLane.lane_store view))= 18 by rewrite E26583 size_cat W26587 size_nseq.
 have EqPad:=CLUIEquations.equation view  14  55972%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 55972%num 55973%num 46(nseq 46 true)(nseq 46 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 55972%num(ActualRegisterLane.lane_store view))= 46.
 { rewrite Padding. destruct(~~is_zero(Store.acc 55973%num(ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=T26583.
 have EqCat:=CLUIEquations.equation view  15  55969%num _ (erefl _) (erefl true).
 have [TCat Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 55969%num (@Eref VarOrder.T 55972%num)(@Eref VarOrder.T 55971%num) 46 18 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth W26583 EqCat.
 split;first exact TCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (CLUIExtract.actual_extract view 55973%num 55974%num 0 0  13  (erefl _) (erefl true)) (CLUIExtract.actual_extract view 55974%num 55971%num 17 17  12  (erefl _) (erefl true)).
 rewrite(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 18 _ W26583).
 rewrite E26583 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26587 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26588 E26589 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26595 E26591 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E26593 E26592 E26590 E26597 E26596 E26594.
 f_equal.
 generalize(Store.acc 19145%num(ActualRegisterLane.lane_store view))=>word.
 do 13 (destruct word as [|? word];first reflexivity). reflexivity.

Qed.
End Actual.
End ReferenceCLUIImmediatePayload.
Module RFCLUIReference.
Lemma actual_value {choices phase previous inputs states}(view:edge_view choices phase previous inputs states) :
 Store.acc 55970%num(lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(Store.acc 19145%num(lane_store view)).
Proof.
 have [T V]:=ReferenceCLUIImmediatePayload.actual_typed_immediate view.
 rewrite (CLUIEquations.reference_value view 16 55970%num 55969%num 64 Logic.eq_refl Logic.eq_refl T) V.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
 set word:=Store.acc 19145%num(lane_store view).
 change (size(sext 46(cat(nseq 12 false)(cat(extract 6 2 word)(extract 12 12 word))))=64).
 by rewrite size_sext (size_cat(nseq 12 false)(cat(extract 6 2 word)(extract 12 12 word))) (size_cat(extract 6 2 word)(extract 12 12 word)) size_nseq !size_extract.
Qed.
Print Assumptions actual_value.
End RFCLUIReference.
