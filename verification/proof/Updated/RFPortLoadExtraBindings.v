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
From NutUpdated Require Import RFPortLoadBindings RFPortLoadFormats RFPortLoadSelect.
From NutProof Require Import ImmediatePayloadNodeSemantics DecoderMaskProjection.
From NutUpdated Require Import RFPortLoadReferenceShift.
Module RefExtraBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_44702;lo_module_0_stmt_44703;lo_module_0_stmt_44704;lo_module_0_stmt_44705;lo_module_0_stmt_44706;lo_module_0_stmt_44707;lo_module_0_stmt_44708;lo_module_0_stmt_44709;lo_module_0_stmt_44710;lo_module_0_stmt_44711;lo_module_0_stmt_44712;lo_module_0_stmt_44713;lo_module_0_stmt_44717;lo_module_0_stmt_44719;lo_module_0_stmt_44721;lo_module_0_stmt_46622;lo_module_0_stmt_46623;lo_module_0_stmt_46624;lo_module_0_stmt_46625;lo_module_0_stmt_46626;lo_module_0_stmt_46627;lo_module_0_stmt_46628;lo_module_0_stmt_46629;lo_module_0_stmt_46630;lo_module_0_stmt_46631;lo_module_0_stmt_46632;lo_module_0_stmt_46633;lo_module_0_stmt_46637;lo_module_0_stmt_46638;lo_module_0_stmt_46639;lo_module_0_stmt_46640;lo_module_0_stmt_46641;lo_module_0_stmt_46643;lo_module_0_stmt_47477;lo_module_0_stmt_47478;lo_module_0_stmt_47479;lo_module_0_stmt_47480;lo_module_0_stmt_47481;lo_module_0_stmt_47482;lo_module_0_stmt_47483;lo_module_0_stmt_47484;lo_module_0_stmt_47485;lo_module_0_stmt_47486;lo_module_0_stmt_47487;lo_module_0_stmt_47488;lo_module_0_stmt_47516;lo_module_0_stmt_47517;lo_module_0_stmt_47518;lo_module_0_stmt_47519;lo_module_0_stmt_47520;lo_module_0_stmt_47522;lo_module_0_stmt_50675;lo_module_0_stmt_50676;lo_module_0_stmt_50677;lo_module_0_stmt_50678;lo_module_0_stmt_50679;lo_module_0_stmt_50680;lo_module_0_stmt_50681;lo_module_0_stmt_50682;lo_module_0_stmt_50683;lo_module_0_stmt_50684;lo_module_0_stmt_50685;lo_module_0_stmt_50686;lo_module_0_stmt_50690;lo_module_0_stmt_50692;lo_module_0_stmt_50694;lo_module_0_stmt_51525;lo_module_0_stmt_51526;lo_module_0_stmt_51527;lo_module_0_stmt_51528;lo_module_0_stmt_51529;lo_module_0_stmt_51530;lo_module_0_stmt_51531;lo_module_0_stmt_51532;lo_module_0_stmt_51533;lo_module_0_stmt_51534;lo_module_0_stmt_51535;lo_module_0_stmt_51536;lo_module_0_stmt_51541;lo_module_0_stmt_51543;lo_module_0_stmt_51545].
Definition positions:seq nat:=[::44702;44703;44704;44705;44706;44707;44708;44709;44710;44711;44712;44713;44717;44719;44721;46622;46623;46624;46625;46626;46627;46628;46629;46630;46631;46632;46633;46637;46638;46639;46640;46641;46643;47477;47478;47479;47480;47481;47482;47483;47484;47485;47486;47487;47488;47516;47517;47518;47519;47520;47522;50675;50676;50677;50678;50679;50680;50681;50682;50683;50684;50685;50686;50690;50692;50694;51525;51526;51527;51528;51529;51530;51531;51532;51533;51534;51535;51536;51541;51543;51545].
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
