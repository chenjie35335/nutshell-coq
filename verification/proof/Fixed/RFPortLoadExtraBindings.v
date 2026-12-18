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
Module RefExtraBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_44720;lo_module_0_stmt_44721;lo_module_0_stmt_44722;lo_module_0_stmt_44723;lo_module_0_stmt_44724;lo_module_0_stmt_44725;lo_module_0_stmt_44726;lo_module_0_stmt_44727;lo_module_0_stmt_44728;lo_module_0_stmt_44729;lo_module_0_stmt_44730;lo_module_0_stmt_44731;lo_module_0_stmt_44735;lo_module_0_stmt_44737;lo_module_0_stmt_44739;lo_module_0_stmt_46640;lo_module_0_stmt_46641;lo_module_0_stmt_46642;lo_module_0_stmt_46643;lo_module_0_stmt_46644;lo_module_0_stmt_46645;lo_module_0_stmt_46646;lo_module_0_stmt_46647;lo_module_0_stmt_46648;lo_module_0_stmt_46649;lo_module_0_stmt_46650;lo_module_0_stmt_46651;lo_module_0_stmt_46655;lo_module_0_stmt_46656;lo_module_0_stmt_46657;lo_module_0_stmt_46658;lo_module_0_stmt_46659;lo_module_0_stmt_46661;lo_module_0_stmt_47495;lo_module_0_stmt_47496;lo_module_0_stmt_47497;lo_module_0_stmt_47498;lo_module_0_stmt_47499;lo_module_0_stmt_47500;lo_module_0_stmt_47501;lo_module_0_stmt_47502;lo_module_0_stmt_47503;lo_module_0_stmt_47504;lo_module_0_stmt_47505;lo_module_0_stmt_47506;lo_module_0_stmt_47534;lo_module_0_stmt_47535;lo_module_0_stmt_47536;lo_module_0_stmt_47537;lo_module_0_stmt_47538;lo_module_0_stmt_47540;lo_module_0_stmt_50693;lo_module_0_stmt_50694;lo_module_0_stmt_50695;lo_module_0_stmt_50696;lo_module_0_stmt_50697;lo_module_0_stmt_50698;lo_module_0_stmt_50699;lo_module_0_stmt_50700;lo_module_0_stmt_50701;lo_module_0_stmt_50702;lo_module_0_stmt_50703;lo_module_0_stmt_50704;lo_module_0_stmt_50708;lo_module_0_stmt_50710;lo_module_0_stmt_50712;lo_module_0_stmt_51543;lo_module_0_stmt_51544;lo_module_0_stmt_51545;lo_module_0_stmt_51546;lo_module_0_stmt_51547;lo_module_0_stmt_51548;lo_module_0_stmt_51549;lo_module_0_stmt_51550;lo_module_0_stmt_51551;lo_module_0_stmt_51552;lo_module_0_stmt_51553;lo_module_0_stmt_51554;lo_module_0_stmt_51559;lo_module_0_stmt_51561;lo_module_0_stmt_51563].
Definition positions:seq nat:=[::44720;44721;44722;44723;44724;44725;44726;44727;44728;44729;44730;44731;44735;44737;44739;46640;46641;46642;46643;46644;46645;46646;46647;46648;46649;46650;46651;46655;46656;46657;46658;46659;46661;47495;47496;47497;47498;47499;47500;47501;47502;47503;47504;47505;47506;47534;47535;47536;47537;47538;47540;50693;50694;50695;50696;50697;50698;50699;50700;50701;50702;50703;50704;50708;50710;50712;51543;51544;51545;51546;51547;51548;51549;51550;51551;51552;51553;51554;51559;51561;51563].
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
End RefExtraBindings.
Module RefExtraTypes.
Definition fields:seq(VarOrder.T*fgtyp):=[::(53066%num,Fuint 64)].
Definition table:=propagate_node_types RefExtraBindings.statements(frontier_type_table fields).
Definition targets3:seq VarOrder.T:=[::53747%num;53074%num;57503%num;56831%num].
Lemma checked3 : check_type_targets targets3(Fuint 3)table=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets6:seq VarOrder.T:=[::53739%num;53065%num;57495%num;56823%num].
Lemma checked6 : check_type_targets targets6(Fuint 6)table=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets32:seq VarOrder.T:=[::57486%num;57487%num;56795%num;56796%num].
Lemma checked32 : check_type_targets targets32(Fuint 32)table=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets64:seq VarOrder.T:=[::53731%num;53730%num;53732%num;53734%num;53737%num;53738%num;53066%num;53740%num;53742%num;53744%num;53057%num;53056%num;53058%num;53060%num;53063%num;53064%num;53067%num;53069%num;53071%num;57485%num;57484%num;57490%num;57493%num;57494%num;57496%num;57498%num;57500%num;56794%num;56793%num;56799%num;56821%num;56822%num;56824%num;56826%num;56828%num;59253%num;59252%num;59254%num;59256%num;59259%num;59260%num;59262%num;59264%num;59266%num].
Lemma checked64 : check_type_targets targets64(Fuint 64)table=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets:=targets64.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp RefExtraBindings.statements.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontiers : frontier_type_facts (ActualFlatEdgeView.view_types view) fields.
Proof. constructor;last constructor. exact(proj1(RefLoadShiftMath.actual_raw view)). Qed.
Lemma equations : List.Forall (type_node_equation (ActualFlatEdgeView.view_types view)) RefExtraBindings.statements.
Proof.
 apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ RefExtraBindings.source_nodes Member.
 have Pending:=RefExtraBindings.pending st Member.
 destruct st;try discriminate Tag. exact(ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma actual targets width : check_type_targets targets (Fuint width) table=true ->
 forall id, List.In id targets -> TE.vtyp id (ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=>Check id Member. unfold table in Check.
 exact (checked_type_targets_sound fields RefExtraBindings.statements targets (Fuint width) (ActualFlatEdgeView.view_types view) frontiers equations Check id Member).
Qed.
Lemma type3 id : id \in targets3 -> TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 3.
Proof. move=>Member. apply(actual _ _ checked3 id). exact(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Member). Qed.
Lemma type6 id : id \in targets6 -> TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 6.
Proof. move=>Member. apply(actual _ _ checked6 id). exact(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Member). Qed.
Lemma type32 id : id \in targets32 -> TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 32.
Proof. move=>Member. apply(actual _ _ checked32 id). exact(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Member). Qed.
Lemma type64 id : id \in targets64 -> TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. move=>Member. apply(actual _ _ checked64 id). exact(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Member). Qed.
Lemma node_type id : List.In id targets -> TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(actual _ _ checked64 id). Qed.
End Actual.
End RefExtraTypes.
Module RefExtraEquations.
Local Opaque lo_module_0_stmts RefExtraBindings.statements TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equation position sink body :
 nth (@Sskip VarOrder.T) RefExtraBindings.statements position = @Snode VarOrder.T sink body ->
 position < size RefExtraBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
 (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) sink body.
Proof.
 move=>Same Valid.
 have Member:=nth_list_member _ (@Sskip VarOrder.T) RefExtraBindings.statements position Valid.
 rewrite Same in Member.
 exact(ActualFlatEdgeView.view_nodes view _ _ (RefExtraBindings.pending _ Member)).
Qed.
Lemma reference_value position sink source width :
 nth (@Sskip VarOrder.T) RefExtraBindings.statements position = @Snode VarOrder.T sink (@Eref VarOrder.T source) ->
 position < size RefExtraBindings.statements ->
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
End RefExtraEquations.
