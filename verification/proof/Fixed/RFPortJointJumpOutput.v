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
From NutFixed Require Import DUTAdd64Actual RFPortAdd RFPortSub RFPortShiftRef RFPortShiftDUT RFPortShift RFPortPaired RFPortJoint.
From NutProof Require ALUComparisonMath ALUXorSignMath ALUExtendedSubtractionMath.
Import RFSub RFAdd.
From NutFixed Require Import RFPortCompare.
Module RFIndexed.
Definition nodes : seq C.stmt := [::lo_module_0_stmt_48294;lo_module_0_stmt_48171;lo_module_0_stmt_48170;lo_module_0_stmt_48142;lo_module_0_stmt_48141;lo_module_0_stmt_37944;lo_module_0_stmt_37946;lo_module_0_stmt_37943;lo_module_0_stmt_37795;lo_module_0_stmt_37797;lo_module_0_stmt_37794;lo_module_0_stmt_37308;lo_module_0_stmt_37585;lo_module_0_stmt_37307;lo_module_0_stmt_17519;lo_module_0_stmt_17591;lo_module_0_stmt_17584;lo_module_0_stmt_17583;lo_module_0_stmt_17582;lo_module_0_stmt_17581;lo_module_0_stmt_17580;lo_module_0_stmt_17579;lo_module_0_stmt_17585;lo_module_0_stmt_17586;lo_module_0_stmt_17587;lo_module_0_stmt_17588;lo_module_0_stmt_17589;lo_module_0_stmt_17590].
Lemma correct : all (check_node dictionary) nodes.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary.
Lemma equation {choices phase old sample final} (view:edge_view choices phase old sample final)
 (i:nat) id e : List.nth i nodes (@Sskip VarOrder.T)=@Snode VarOrder.T id e -> Nat.ltb i (List.length nodes) = true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) id e.
Proof.
 move=> Eq Bound. have H : List.In (List.nth i nodes (@Sskip VarOrder.T)) nodes.
 { apply List.nth_In. exact (proj1 (Nat.ltb_lt _ _) Bound). }
 have Found := N.all_list_member _ _ _ _ correct H.
 rewrite Eq in Found. apply(view_nodes view). unfold nut_pending. apply List.filter_In.
 exact (conj (find_member _ Found) Logic.eq_refl).
Qed.
End RFIndexed.
From NutFixed Require Import RFPortLink.
Module RFJointJumpOutput.
Section View.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem wide n:
 extract 4 4 (from_nat 7 n)=[::true] ->
 Store.acc 76115%num(ActualRegisterLane.lane_store view)=from_nat 7 n ->
 Store.acc 80960%num(ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 76393%num(ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (RFLinkPC.pc_sign_extension39(Store.acc 76112%num(ActualRegisterLane.lane_store view)))(from_nat 3 4)).
Proof.
 move=>Bit Selected Normal32.
 have Node:=RFIndexed.equation view 14 80852%num _ Logic.eq_refl Logic.eq_refl.
 have[_[word[Value Sink]]]:=Node.
 change(Some(extract 4 4(Store.acc 76115%num(ActualRegisterLane.lane_store view)))=Some word)in Value.
 have Same:=Some_inj Value. subst word.
 change(Store.acc 80852%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 4 4(Store.acc 76115%num(ActualRegisterLane.lane_store view))))in Sink.
 have Control:Store.acc 80852%num(ActualRegisterLane.lane_store view)=[::true].
 { by rewrite Sink Selected Bit. }
 have Outer:=DUTALUBitwise64LocalOutput.mux_value view 80783%num 80852%num 80957%num 80956%num true
  ltac:(cbn[DUTALUBitwise64Bindings.statements List.In];tauto)
  ltac:(apply DUTALUBitwise64LocalFacts.type64;cbn[DUTALUBitwise64Bindings.targets64 List.In];tauto)
  ltac:(apply DUTALUBitwise64LocalFacts.type65;cbn[DUTALUBitwise64Bindings.targets65 List.In];tauto)Control.
 have MuxEq:=RFIndexed.equation view 15 80957%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Mux]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ MuxEq Logic.eq_refl.
 have TL:=DUTJumpLinkPCValue.type64 view 80959%num(or_intror(or_introl Logic.eq_refl)).
 have TR:=DUTJumpLinkPCValue.type64 view 80958%num(or_intror(or_intror(or_introl Logic.eq_refl))).
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64(@Eref VarOrder.T 80960%num)(@Eref VarOrder.T 80959%num)(@Eref VarOrder.T 80958%num)_ _ TL TR)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Normal32 in Mux.
 cbn[LoFirrtl.type_of_fexpr]in Mux. rewrite TL TR maxnn in Mux.
 have Width:size(Store.acc 80957%num(ActualRegisterLane.lane_store view))=64 by rewrite Mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(DUTALUBitwise64LocalOutput.output_low view)Outer NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:64<=65)).
 have Keep:low 64(zext 1(Store.acc 80957%num(ActualRegisterLane.lane_store view)))=Store.acc 80957%num(ActualRegisterLane.lane_store view).
 { by rewrite -Width low_zext. }
 rewrite Keep Mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (DUTJumpLinkPCValue.link_four view).
 exact(low_low _ (leqnn 64)).
Qed.
Theorem short n:
 extract 4 4 (from_nat 7 n)=[::true] ->
 Store.acc 76115%num(ActualRegisterLane.lane_store view)=from_nat 7 n ->
 Store.acc 80960%num(ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 76393%num(ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (RFLinkPC.pc_sign_extension39(Store.acc 76112%num(ActualRegisterLane.lane_store view)))(from_nat 2 2)).
Proof.
 move=>Bit Selected Short.
 have Node:=RFIndexed.equation view 14 80852%num _ Logic.eq_refl Logic.eq_refl.
 have[_[word[Value Sink]]]:=Node.
 change(Some(extract 4 4(Store.acc 76115%num(ActualRegisterLane.lane_store view)))=Some word)in Value.
 have Same:=Some_inj Value. subst word.
 change(Store.acc 80852%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 4 4(Store.acc 76115%num(ActualRegisterLane.lane_store view))))in Sink.
 have Control:Store.acc 80852%num(ActualRegisterLane.lane_store view)=[::true].
 { by rewrite Sink Selected Bit. }
 have Outer:=DUTALUBitwise64LocalOutput.mux_value view 80783%num 80852%num 80957%num 80956%num true
  ltac:(cbn[DUTALUBitwise64Bindings.statements List.In];tauto)
  ltac:(apply DUTALUBitwise64LocalFacts.type64;cbn[DUTALUBitwise64Bindings.targets64 List.In];tauto)
  ltac:(apply DUTALUBitwise64LocalFacts.type65;cbn[DUTALUBitwise64Bindings.targets65 List.In];tauto)Control.
 have MuxEq:=RFIndexed.equation view 15 80957%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Mux]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ MuxEq Logic.eq_refl.
 have TL:=RFShortPC.type64 view 80959%num(or_intror(or_introl Logic.eq_refl)).
 have TR:=RFShortPC.type64 view 80958%num(or_intror(or_intror(or_introl Logic.eq_refl))).
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64(@Eref VarOrder.T 80960%num)(@Eref VarOrder.T 80959%num)(@Eref VarOrder.T 80958%num)_ _ TL TR)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Short in Mux.
 cbn[LoFirrtl.type_of_fexpr]in Mux. rewrite TL TR maxnn in Mux.
 have Width:size(Store.acc 80957%num(ActualRegisterLane.lane_store view))=64 by rewrite Mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(DUTALUBitwise64LocalOutput.output_low view)Outer NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:64<=65)).
 have Keep:low 64(zext 1(Store.acc 80957%num(ActualRegisterLane.lane_store view)))=Store.acc 80957%num(ActualRegisterLane.lane_store view).
 { by rewrite -Width low_zext. }
 rewrite Keep Mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (RFShortPC.link_two view).
 exact(low_low _ (leqnn 64)).
Qed.
End View.
Definition variant:= (RFLink.kind*{n:nat|extract 4 4 (from_nat 7 n)=[::true]})%type.
Definition output (k:variant):=RFLink.output k.1.
Definition tag (k:variant):=proj1_sig k.2.
Definition operands (k:variant):=RFLink.operands k.1.
Definition accepts:=RFPaired.accepts output tag operands.
Theorem checked:RFJoint.proved accepts.
Proof.
 apply (RFPaired.checked output tag operands).
 move=> choices p0 old0 inp0 s0 p1 old1 inp1 s1 d r [k [n Bit]] Code [X Y].
 change (Store.acc 76115%num (lane_store d)=from_nat 7 n) in Code.
 destruct k;cbn [operands output fst RFLink.output RFLink.wide] in Y |- *.
 - have T := ReferenceJumpLinkArithmetic.actual_value r ReferenceJumpLinkArithmetic.JAL.
   cbn [ReferenceJumpLinkArithmetic.result_node] in T.
   by rewrite T (wide d n Bit Code Y) X.
 - have T := ReferenceJumpLinkArithmetic.actual_value r ReferenceJumpLinkArithmetic.JALR.
   cbn [ReferenceJumpLinkArithmetic.result_node] in T.
   by rewrite T (wide d n Bit Code Y) X.
 - have T := RFShortRef.actual_value r RFShortRef.JAL.
   cbn [RFShortRef.tail_node] in T.
   by rewrite T (short d n Bit Code Y) X.
 - have T := RFShortRef.actual_value r RFShortRef.JALR.
   cbn [RFShortRef.tail_node] in T.
   by rewrite T (short d n Bit Code Y) X.
Qed.
Print Assumptions checked.
End RFJointJumpOutput.
