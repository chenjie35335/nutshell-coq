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
From NutFixed Require Import CheckerSnapshot.
From NutProof Require Import DecoderMaskProjection.
From NutFixed Require Import RFPortLoadReferenceShift RFPortLoadReferenceFormat.
Module RefLoadMaskTypes.
Definition targets64:seq VarOrder.T:=[::59662%num;59664%num;59666%num;63074%num;63076%num;63078%num;63474%num;63476%num;63478%num;63877%num;63879%num;63881%num;64280%num;64282%num;64284%num;64667%num;64669%num;64671%num].
Lemma checked64 : check_type_targets targets64 (Fuint 64) RefLoadShiftTypes.table=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts TE.vtyp RefLoadShiftTypes.table.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma node64 id : List.In id targets64 -> TE.vtyp id (ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(RefLoadShiftTypes.actual view _ _ checked64 id). Qed.
End Actual.
End RefLoadMaskTypes.
Module RefLoadMasks.










Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.lane_store view.
Theorem actual_mask k:Store.acc(RefLoadShift.maskid k)store=ones(RefLoadShift.width k)++zeros(64-RefLoadShift.width k).
Proof.
 destruct k.
 - have NN32735:=RefLoadShift.equation view 64673%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32735]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32735 erefl.
   change(Store.acc 64673%num store=[::true])in V32735.
   have NN32733:=RefLoadShift.equation view 64671%num (@Emux VarOrder.T (@Eref VarOrder.T (64673%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32733]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32733 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V32733. cbn[LoFirrtl.type_of_fexpr]in V32733.
   rewrite ?V32735 in V32733.
   change(Store.acc 64671%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32733.
   have NN32734:=RefLoadShift.equation view 64672%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32734]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32734 erefl.
   change(Store.acc 64672%num store=[::false])in V32734.
   have NN32731:=RefLoadShift.equation view 64669%num (@Emux VarOrder.T (@Eref VarOrder.T (64672%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (64671%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32731]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32731 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V32731. cbn[LoFirrtl.type_of_fexpr]in V32731.
   rewrite(RefLoadMaskTypes.node64 view 64671%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V32731.
   rewrite ?V32734 in V32731.
   rewrite ?V32733 in V32731.
   change(Store.acc 64669%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32731.
   have NN32732:=RefLoadShift.equation view 64670%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32732]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32732 erefl.
   change(Store.acc 64670%num store=[::false])in V32732.
   have NN32729:=RefLoadShift.equation view 64667%num (@Emux VarOrder.T (@Eref VarOrder.T (64670%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (64669%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32729]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32729 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V32729. cbn[LoFirrtl.type_of_fexpr]in V32729.
   rewrite(RefLoadMaskTypes.node64 view 64669%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V32729.
   rewrite ?V32732 in V32729.
   rewrite ?V32731 in V32729.
   change(Store.acc 64667%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32729.
   have NN32730:=RefLoadShift.equation view 64668%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32730]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32730 erefl.
   change(Store.acc 64668%num store=[::false])in V32730.
   have NN32543:=RefLoadShift.equation view 64664%num (@Emux VarOrder.T (@Eref VarOrder.T (64668%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (64667%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32543]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32543 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V32543. cbn[LoFirrtl.type_of_fexpr]in V32543.
   rewrite(RefLoadMaskTypes.node64 view 64667%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V32543.
   rewrite ?V32730 in V32543.
   rewrite ?V32729 in V32543.
   change(Store.acc 64664%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32543.
   exact V32543.
 - have NN32392:=RefLoadShift.equation view 64286%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32392]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32392 erefl.
   change(Store.acc 64286%num store=[::false])in V32392.
   have NN32390:=RefLoadShift.equation view 64284%num (@Emux VarOrder.T (@Eref VarOrder.T (64286%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32390]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32390 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V32390. cbn[LoFirrtl.type_of_fexpr]in V32390.
   rewrite ?V32392 in V32390.
   change(Store.acc 64284%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32390.
   have NN32391:=RefLoadShift.equation view 64285%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32391]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32391 erefl.
   change(Store.acc 64285%num store=[::true])in V32391.
   have NN32388:=RefLoadShift.equation view 64282%num (@Emux VarOrder.T (@Eref VarOrder.T (64285%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (64284%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32388]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32388 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V32388. cbn[LoFirrtl.type_of_fexpr]in V32388.
   rewrite(RefLoadMaskTypes.node64 view 64284%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V32388.
   rewrite ?V32391 in V32388.
   rewrite ?V32390 in V32388.
   change(Store.acc 64282%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32388.
   have NN32389:=RefLoadShift.equation view 64283%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32389]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32389 erefl.
   change(Store.acc 64283%num store=[::false])in V32389.
   have NN32386:=RefLoadShift.equation view 64280%num (@Emux VarOrder.T (@Eref VarOrder.T (64283%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (64282%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32386]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32386 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V32386. cbn[LoFirrtl.type_of_fexpr]in V32386.
   rewrite(RefLoadMaskTypes.node64 view 64282%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V32386.
   rewrite ?V32389 in V32386.
   rewrite ?V32388 in V32386.
   change(Store.acc 64280%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32386.
   have NN32387:=RefLoadShift.equation view 64281%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32387]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32387 erefl.
   change(Store.acc 64281%num store=[::false])in V32387.
   have NN32200:=RefLoadShift.equation view 64277%num (@Emux VarOrder.T (@Eref VarOrder.T (64281%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (64280%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32200]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32200 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V32200. cbn[LoFirrtl.type_of_fexpr]in V32200.
   rewrite(RefLoadMaskTypes.node64 view 64280%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V32200.
   rewrite ?V32387 in V32200.
   rewrite ?V32386 in V32200.
   change(Store.acc 64277%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32200.
   exact V32200.
 - have NN32033:=RefLoadShift.equation view 63883%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32033]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32033 erefl.
   change(Store.acc 63883%num store=[::false])in V32033.
   have NN32031:=RefLoadShift.equation view 63881%num (@Emux VarOrder.T (@Eref VarOrder.T (63883%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32031]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32031 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V32031. cbn[LoFirrtl.type_of_fexpr]in V32031.
   rewrite ?V32033 in V32031.
   change(Store.acc 63881%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32031.
   have NN32032:=RefLoadShift.equation view 63882%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32032]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32032 erefl.
   change(Store.acc 63882%num store=[::false])in V32032.
   have NN32029:=RefLoadShift.equation view 63879%num (@Emux VarOrder.T (@Eref VarOrder.T (63882%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (63881%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32029]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32029 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V32029. cbn[LoFirrtl.type_of_fexpr]in V32029.
   rewrite(RefLoadMaskTypes.node64 view 63881%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V32029.
   rewrite ?V32032 in V32029.
   rewrite ?V32031 in V32029.
   change(Store.acc 63879%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32029.
   have NN32030:=RefLoadShift.equation view 63880%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32030]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32030 erefl.
   change(Store.acc 63880%num store=[::true])in V32030.
   have NN32027:=RefLoadShift.equation view 63877%num (@Emux VarOrder.T (@Eref VarOrder.T (63880%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (63879%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32027]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32027 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V32027. cbn[LoFirrtl.type_of_fexpr]in V32027.
   rewrite(RefLoadMaskTypes.node64 view 63879%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V32027.
   rewrite ?V32030 in V32027.
   rewrite ?V32029 in V32027.
   change(Store.acc 63877%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V32027.
   have NN32028:=RefLoadShift.equation view 63878%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V32028]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN32028 erefl.
   change(Store.acc 63878%num store=[::false])in V32028.
   have NN31841:=RefLoadShift.equation view 63874%num (@Emux VarOrder.T (@Eref VarOrder.T (63878%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (63877%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31841]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31841 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V31841. cbn[LoFirrtl.type_of_fexpr]in V31841.
   rewrite(RefLoadMaskTypes.node64 view 63877%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V31841.
   rewrite ?V32028 in V31841.
   rewrite ?V32027 in V31841.
   change(Store.acc 63874%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31841.
   exact V31841.
 - have NN31673:=RefLoadShift.equation view 63480%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31673]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31673 erefl.
   change(Store.acc 63480%num store=[::true])in V31673.
   have NN31671:=RefLoadShift.equation view 63478%num (@Emux VarOrder.T (@Eref VarOrder.T (63480%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31671]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31671 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V31671. cbn[LoFirrtl.type_of_fexpr]in V31671.
   rewrite ?V31673 in V31671.
   change(Store.acc 63478%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31671.
   have NN31672:=RefLoadShift.equation view 63479%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31672]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31672 erefl.
   change(Store.acc 63479%num store=[::false])in V31672.
   have NN31669:=RefLoadShift.equation view 63476%num (@Emux VarOrder.T (@Eref VarOrder.T (63479%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (63478%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31669]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31669 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V31669. cbn[LoFirrtl.type_of_fexpr]in V31669.
   rewrite(RefLoadMaskTypes.node64 view 63478%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V31669.
   rewrite ?V31672 in V31669.
   rewrite ?V31671 in V31669.
   change(Store.acc 63476%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31669.
   have NN31670:=RefLoadShift.equation view 63477%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31670]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31670 erefl.
   change(Store.acc 63477%num store=[::false])in V31670.
   have NN31667:=RefLoadShift.equation view 63474%num (@Emux VarOrder.T (@Eref VarOrder.T (63477%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (63476%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31667]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31667 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V31667. cbn[LoFirrtl.type_of_fexpr]in V31667.
   rewrite(RefLoadMaskTypes.node64 view 63476%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V31667.
   rewrite ?V31670 in V31667.
   rewrite ?V31669 in V31667.
   change(Store.acc 63474%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31667.
   have NN31668:=RefLoadShift.equation view 63475%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31668]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31668 erefl.
   change(Store.acc 63475%num store=[::false])in V31668.
   have NN31480:=RefLoadShift.equation view 63471%num (@Emux VarOrder.T (@Eref VarOrder.T (63475%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (63474%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31480]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31480 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V31480. cbn[LoFirrtl.type_of_fexpr]in V31480.
   rewrite(RefLoadMaskTypes.node64 view 63474%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V31480.
   rewrite ?V31668 in V31480.
   rewrite ?V31667 in V31480.
   change(Store.acc 63471%num store=[::true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31480.
   exact V31480.
 - have NN31369:=RefLoadShift.equation view 63080%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31369]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31369 erefl.
   change(Store.acc 63080%num store=[::false])in V31369.
   have NN31367:=RefLoadShift.equation view 63078%num (@Emux VarOrder.T (@Eref VarOrder.T (63080%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31367]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31367 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V31367. cbn[LoFirrtl.type_of_fexpr]in V31367.
   rewrite ?V31369 in V31367.
   change(Store.acc 63078%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31367.
   have NN31368:=RefLoadShift.equation view 63079%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31368]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31368 erefl.
   change(Store.acc 63079%num store=[::true])in V31368.
   have NN31365:=RefLoadShift.equation view 63076%num (@Emux VarOrder.T (@Eref VarOrder.T (63079%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (63078%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31365]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31365 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V31365. cbn[LoFirrtl.type_of_fexpr]in V31365.
   rewrite(RefLoadMaskTypes.node64 view 63078%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V31365.
   rewrite ?V31368 in V31365.
   rewrite ?V31367 in V31365.
   change(Store.acc 63076%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31365.
   have NN31366:=RefLoadShift.equation view 63077%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31366]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31366 erefl.
   change(Store.acc 63077%num store=[::false])in V31366.
   have NN31363:=RefLoadShift.equation view 63074%num (@Emux VarOrder.T (@Eref VarOrder.T (63077%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (63076%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31363]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31363 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V31363. cbn[LoFirrtl.type_of_fexpr]in V31363.
   rewrite(RefLoadMaskTypes.node64 view 63076%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V31363.
   rewrite ?V31366 in V31363.
   rewrite ?V31365 in V31363.
   change(Store.acc 63074%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31363.
   have NN31364:=RefLoadShift.equation view 63075%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31364]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31364 erefl.
   change(Store.acc 63075%num store=[::false])in V31364.
   have NN31177:=RefLoadShift.equation view 63071%num (@Emux VarOrder.T (@Eref VarOrder.T (63075%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (63074%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V31177]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN31177 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V31177. cbn[LoFirrtl.type_of_fexpr]in V31177.
   rewrite(RefLoadMaskTypes.node64 view 63074%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V31177.
   rewrite ?V31364 in V31177.
   rewrite ?V31363 in V31177.
   change(Store.acc 63071%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V31177.
   exact V31177.
 - have NN29052:=RefLoadShift.equation view 59668%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V29052]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN29052 erefl.
   change(Store.acc 59668%num store=[::false])in V29052.
   have NN29050:=RefLoadShift.equation view 59666%num (@Emux VarOrder.T (@Eref VarOrder.T (59668%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V29050]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN29050 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V29050. cbn[LoFirrtl.type_of_fexpr]in V29050.
   rewrite ?V29052 in V29050.
   change(Store.acc 59666%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V29050.
   have NN29051:=RefLoadShift.equation view 59667%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V29051]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN29051 erefl.
   change(Store.acc 59667%num store=[::false])in V29051.
   have NN29048:=RefLoadShift.equation view 59664%num (@Emux VarOrder.T (@Eref VarOrder.T (59667%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (59666%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V29048]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN29048 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V29048. cbn[LoFirrtl.type_of_fexpr]in V29048.
   rewrite(RefLoadMaskTypes.node64 view 59666%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V29048.
   rewrite ?V29051 in V29048.
   rewrite ?V29050 in V29048.
   change(Store.acc 59664%num store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V29048.
   have NN29049:=RefLoadShift.equation view 59665%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V29049]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN29049 erefl.
   change(Store.acc 59665%num store=[::true])in V29049.
   have NN29046:=RefLoadShift.equation view 59662%num (@Emux VarOrder.T (@Eref VarOrder.T (59665%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (59664%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V29046]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN29046 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V29046. cbn[LoFirrtl.type_of_fexpr]in V29046.
   rewrite(RefLoadMaskTypes.node64 view 59664%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V29046.
   rewrite ?V29049 in V29046.
   rewrite ?V29048 in V29046.
   change(Store.acc 59662%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V29046.
   have NN29047:=RefLoadShift.equation view 59663%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V29047]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN29047 erefl.
   change(Store.acc 59663%num store=[::false])in V29047.
   have NN28860:=RefLoadShift.equation view 59659%num (@Emux VarOrder.T (@Eref VarOrder.T (59663%num)) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (59662%num))) ltac:(cbn[RefLoadShiftBindings.statements List.In];tauto).
   have[_ V28860]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN28860 erefl.
   rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V28860. cbn[LoFirrtl.type_of_fexpr]in V28860.
   rewrite(RefLoadMaskTypes.node64 view 59662%num ltac:(cbn[RefLoadMaskTypes.targets64 List.In];tauto))in V28860.
   rewrite ?V29047 in V28860.
   rewrite ?V29046 in V28860.
   change(Store.acc 59659%num store=[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false])in V28860.
   exact V28860.
Qed.
Lemma calculate_mask k word:
 DUTLoadNarrowFormatSelect.calculate k(andB word(ones(RefLoadShift.width k)++zeros(64-RefLoadShift.width k)))=DUTLoadNarrowFormatSelect.calculate k word.
Proof.
 destruct k;unfold DUTLoadNarrowFormatSelect.calculate,RefLoadShift.width.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(sext 56(andB(low 8 word)(ones 8))=sext 56(low 8 word)).
   have Keep:=andB1(low 8 word). rewrite size_low in Keep. by rewrite Keep.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(sext 48(andB(low 16 word)(ones 16))=sext 48(low 16 word)).
   have Keep:=andB1(low 16 word). rewrite size_low in Keep. by rewrite Keep.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(sext 32(andB(low 32 word)(ones 32))=sext 32(low 32 word)).
   have Keep:=andB1(low 32 word). rewrite size_low in Keep. by rewrite Keep.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(zext 56(andB(low 8 word)(ones 8))=zext 56(low 8 word)).
   have Keep:=andB1(low 8 word). rewrite size_low in Keep. by rewrite Keep.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(zext 48(andB(low 16 word)(ones 16))=zext 48(low 16 word)).
   have Keep:=andB1(low 16 word). rewrite size_low in Keep. by rewrite Keep.
 - rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(zext 32(andB(low 32 word)(ones 32))=zext 32(low 32 word)).
   have Keep:=andB1(low 32 word). rewrite size_low in Keep. by rewrite Keep.
Qed.
Lemma masked_response_leaf k :
 Store.acc (ReferenceNarrowLoadDataShape.leaf k) store =
 DUTLoadNarrowFormatSelect.calculate k
 (andB (RefLoadShiftMath.read_shift (Store.acc (RefLoadShift.address k) store) (Store.acc 53066%num store)) (Store.acc (RefLoadShift.maskid k) store)).
Proof.
 rewrite (ReferenceNarrowLoadDataShape.actual_extension view k).
 change (DUTLoadNarrowFormatSelect.calculate k (Store.acc (RefLoadShift.masked k) store) =
 DUTLoadNarrowFormatSelect.calculate k (andB (RefLoadShiftMath.read_shift (Store.acc (RefLoadShift.address k) store) (Store.acc 53066%num store)) (Store.acc (RefLoadShift.maskid k) store))).
 rewrite (RefLoadShift.actual_masked view k).
 destruct k; unfold DUTLoadNarrowFormatSelect.calculate;
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low; reflexivity.
Qed.
Theorem actual_response_leaf k :
 Store.acc (ReferenceNarrowLoadDataShape.leaf k) store =
 DUTLoadNarrowFormatSelect.calculate k
 (RefLoadShiftMath.read_shift (Store.acc (RefLoadShift.address k) store) (Store.acc 53066%num store)).
Proof. by rewrite (masked_response_leaf k) (actual_mask k) calculate_mask. Qed.
End Actual.
Print Assumptions actual_mask.
Print Assumptions actual_response_leaf.
End RefLoadMasks.
