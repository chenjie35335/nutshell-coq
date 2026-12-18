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
Module RFLinkPC.
Definition pc_sign_bit pc := firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
 (extract 0 0 (firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 38 38 pc))).
Definition pc_sign_extension39 pc := firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (cat pc (firrtl.LoCircuit.LoCircuit.fit (Fuint 25)
   (if ~~ is_zero (pc_sign_bit pc) then nseq 25 true else nseq 25 false))).

End RFLinkPC.
Module DUTJumpLinkPCValue.






Definition extra64:seq VarOrder.T:=[::80967%num;80959%num;80958%num].
Lemma extra64_certificate:check_type_targets extra64(Fuint 64)(propagate_node_types DUTALUBitwise64Bindings.type_nodes(frontier_type_table DUTALUBitwise64Bindings.type_frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma type64 {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id extra64 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Nodes]:=DUTALUBitwise64LocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTALUBitwise64Bindings.type_frontier DUTALUBitwise64Bindings.type_nodes extra64(Fuint 64)(ActualFlatEdgeView.view_types view)Frontier Nodes extra64_certificate id Member).
Qed.
Lemma extension_in_view choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (80967%num) (ActualRegisterLane.lane_store view) =
 RFLinkPC.pc_sign_extension39 (Store.acc (76112%num) (ActualRegisterLane.lane_store view)).
Proof.
 have N1:=RFIndexed.equation view 21 80970%num _ Logic.eq_refl Logic.eq_refl.
 have N2:=RFIndexed.equation view 20 80969%num _ Logic.eq_refl Logic.eq_refl.
 have N3:=RFIndexed.equation view 19 80968%num _ Logic.eq_refl Logic.eq_refl.
 have N4:=RFIndexed.equation view 18 80967%num _ Logic.eq_refl Logic.eq_refl.
 have [_ [w1 [E1 S1]]] := N1.
 change (Some (extract 38 38 (Store.acc (76112%num) (ActualRegisterLane.lane_store view))) = Some w1) in E1.
 have Eq1 := Some_inj E1. subst w1.
 change (Store.acc (80970%num) (ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 38 38 (Store.acc (76112%num) (ActualRegisterLane.lane_store view)))) in S1.
 have [_ [w2 [E2 S2]]] := N2.
 change (Some (extract 0 0 (Store.acc (80970%num) (ActualRegisterLane.lane_store view))) = Some w2) in E2.
 have Eq2 := Some_inj E2. subst w2.
 change (Store.acc (80969%num) (ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (80970%num) (ActualRegisterLane.lane_store view)))) in S2.
 rewrite S1 in S2.
 have [T3 [w3 [E3 S3]]] := N3.
 change (TE.vtyp (80968%num) (ActualFlatEdgeView.view_types view) = Fuint 25) in T3.
 change (Some (if ~~ is_zero (Store.acc (80969%num) (ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false) = Some w3) in E3.
 have Eq3 := Some_inj E3. subst w3.
 change (Store.acc (80968%num) (ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 25)
   (if ~~ is_zero (Store.acc (80969%num) (ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false)) in S3.
 rewrite S2 in S3.
 have PCType : TE.vtyp (76112%num) (ActualFlatEdgeView.view_types view) = Fuint 39.
 { apply DUTALUBitwise64LocalFacts.wire_type. cbn[DUTALUBitwise64Bindings.wires List.In];tauto. }
 have [_ [w4 [E4 S4]]] := N4.
 change (Some (LoFirrtl.ebinop_op Bcat
   (TE.vtyp (80968%num) (ActualFlatEdgeView.view_types view))
   (TE.vtyp (76112%num) (ActualFlatEdgeView.view_types view))
   (Store.acc (80968%num) (ActualRegisterLane.lane_store view))
   (Store.acc (76112%num) (ActualRegisterLane.lane_store view))) = Some w4) in E4.
 rewrite T3 PCType in E4.
 change (Some (cat (Store.acc (76112%num) (ActualRegisterLane.lane_store view))
   (Store.acc (80968%num) (ActualRegisterLane.lane_store view))) = Some w4) in E4.
 have Eq4 := Some_inj E4. subst w4.
 cbn [LoFirrtl.type_of_fexpr] in S4. rewrite T3 PCType in S4.
 change (Store.acc (80967%num) (ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
   (cat (Store.acc (76112%num) (ActualRegisterLane.lane_store view))
        (Store.acc (80968%num) (ActualRegisterLane.lane_store view)))) in S4.
 rewrite S3 in S4. exact S4.
Qed.

Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma link_four:
 Store.acc 80959%num(ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (RFLinkPC.pc_sign_extension39(Store.acc 76112%num(ActualRegisterLane.lane_store view)))(from_nat 3 4)).
Proof.
 have PCType:=type64 view 80967%num(or_introl Logic.eq_refl).
 have AddEq:=RFIndexed.equation view 17 80966%num _ Logic.eq_refl Logic.eq_refl.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ AddEq Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite PCType in TA,Add. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 have TailEq:=RFIndexed.equation view 16 80959%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ TailEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 80966%num(ActualRegisterLane.lane_store view))=65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 80959%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 80966%num(ActualRegisterLane.lane_store view))-1)(Store.acc 80966%num(ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65))(extension_in_view choices phase previous inputs states view).
 reflexivity.
Qed.
Definition jump_function (direct:bool):nat:=if direct then 88 else 90.
(* Physical instruction-length selector remains explicit here; it is not a
   PC/result equality and is later recovered from the selected 32-bit word. *)
Theorem selected_output direct:
 Store.acc 76115%num(ActualRegisterLane.lane_store view)=from_nat 7(jump_function direct) ->
 Store.acc 80960%num(ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 76393%num(ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (RFLinkPC.pc_sign_extension39(Store.acc 76112%num(ActualRegisterLane.lane_store view)))(from_nat 3 4)).
Proof.
 move=>Selected Normal32.
 have Node:=RFIndexed.equation view 14 80852%num _ Logic.eq_refl Logic.eq_refl.
 have[_[word[Value Sink]]]:=Node.
 change(Some(extract 4 4(Store.acc 76115%num(ActualRegisterLane.lane_store view)))=Some word)in Value.
 have Same:=Some_inj Value. subst word.
 change(Store.acc 80852%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 4 4(Store.acc 76115%num(ActualRegisterLane.lane_store view))))in Sink.
 have Control:Store.acc 80852%num(ActualRegisterLane.lane_store view)=[::true].
 { rewrite Sink Selected. destruct direct;reflexivity. }
 have Outer:=DUTALUBitwise64LocalOutput.mux_value view 80783%num 80852%num 80957%num 80956%num true
  ltac:(cbn[DUTALUBitwise64Bindings.statements List.In];tauto)
  ltac:(apply DUTALUBitwise64LocalFacts.type64;cbn[DUTALUBitwise64Bindings.targets64 List.In];tauto)
  ltac:(apply DUTALUBitwise64LocalFacts.type65;cbn[DUTALUBitwise64Bindings.targets65 List.In];tauto)Control.
 have MuxEq:=RFIndexed.equation view 15 80957%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Mux]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ MuxEq Logic.eq_refl.
 have TL:=type64 view 80959%num(or_intror(or_introl Logic.eq_refl)).
 have TR:=type64 view 80958%num(or_intror(or_intror(or_introl Logic.eq_refl))).
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64(@Eref VarOrder.T 80960%num)(@Eref VarOrder.T 80959%num)(@Eref VarOrder.T 80958%num)_ _ TL TR)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Normal32 in Mux.
 cbn[LoFirrtl.type_of_fexpr]in Mux. rewrite TL TR maxnn in Mux.
 have Width:size(Store.acc 80957%num(ActualRegisterLane.lane_store view))=64 by rewrite Mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(DUTALUBitwise64LocalOutput.output_low view)Outer NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:64<=65)).
 have Keep:low 64(zext 1(Store.acc 80957%num(ActualRegisterLane.lane_store view)))=Store.acc 80957%num(ActualRegisterLane.lane_store view).
 { by rewrite -Width low_zext. }
 rewrite Keep Mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low link_four.
 exact(low_low _ (leqnn 64)).
Qed.
End Actual.
End DUTJumpLinkPCValue.
Module ReferenceJumpLinkArithmetic.




Lemma pc_width : check_type_targets [::19147%num] (Fuint 64) inferred.
Proof. vm_compute. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Inductive operation:=JAL|JALR.
Definition add_node op:VarOrder.T:=match op with JAL=>65335%num|JALR=>65186%num end.
Definition tail_node op:VarOrder.T:=match op with JAL=>65333%num|JALR=>65184%num end.
Definition result_node op:VarOrder.T:=match op with JAL=>65334%num|JALR=>65185%num end.
Definition add_position op:=match op with JAL=>10|JALR=>7 end.
Definition tail_position op:=match op with JAL=>8|JALR=>5 end.
Definition result_position op:=match op with JAL=>9|JALR=>6 end.
Theorem actual_value op:
 Store.acc(result_node op)(ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (Store.acc 19147%num(ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 have TP:=inherited_types (RFStorage.snapshot view) _ _ pc_width 19147%num ltac:(by left).
 have AddEq:=RFIndexed.equation view(add_position op)(add_node op)(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 19147%num)(@Econst VarOrder.T(Fuint 3)[::false;false;true]))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity).
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ AddEq Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite TP in TA,Add. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 have TailEq:=RFIndexed.equation view(tail_position op)(tail_node op)(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T(add_node op)))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity).
 have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ TailEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,Tail. rewrite TA in TT,Tail.
 change(TE.vtyp(tail_node op)(ActualFlatEdgeView.view_types view)=Fuint 64)in TT.
 have Size:size(Store.acc(add_node op)(ActualRegisterLane.lane_store view))=65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc(tail_node op)(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc(add_node op)(ActualRegisterLane.lane_store view))-1)(Store.acc(add_node op)(ActualRegisterLane.lane_store view))))in Tail.
 have ResultEq:=RFIndexed.equation view(result_position op)(result_node op)(@Eref VarOrder.T(tail_node op))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity).
 have[_ Result]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ResultEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Result. rewrite TT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Result.
 rewrite Result Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)).
 reflexivity.
Qed.
Theorem actual_number op:
 to_Zpos(Store.acc(result_node op)(ActualRegisterLane.lane_store view))=
 ((to_Zpos(Store.acc 19147%num(ActualRegisterLane.lane_store view))+4)mod 2^64)%Z.
Proof. rewrite(actual_value op). exact(dut_add64_modular_value _ _). Qed.
End Actual.
End ReferenceJumpLinkArithmetic.
Module RFShortPC.
Definition extra64:seq VarOrder.T:=[::80962%num;80959%num;80958%num].
Lemma extra64_certificate:check_type_targets extra64(Fuint 64)(propagate_node_types DUTALUBitwise64Bindings.type_nodes(frontier_type_table DUTALUBitwise64Bindings.type_frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma type64 {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id extra64 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Nodes]:=DUTALUBitwise64LocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTALUBitwise64Bindings.type_frontier DUTALUBitwise64Bindings.type_nodes extra64(Fuint 64)(ActualFlatEdgeView.view_types view)Frontier Nodes extra64_certificate id Member).
Qed.
Lemma extension_in_view choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (80962%num) (ActualRegisterLane.lane_store view) =
 RFLinkPC.pc_sign_extension39 (Store.acc (76112%num) (ActualRegisterLane.lane_store view)).
Proof.
 have N1:=RFIndexed.equation view 22 80965%num _ Logic.eq_refl Logic.eq_refl.
 have N2:=RFIndexed.equation view 23 80964%num _ Logic.eq_refl Logic.eq_refl.
 have N3:=RFIndexed.equation view 24 80963%num _ Logic.eq_refl Logic.eq_refl.
 have N4:=RFIndexed.equation view 25 80962%num _ Logic.eq_refl Logic.eq_refl.
 have [_ [w1 [E1 S1]]] := N1.
 change (Some (extract 38 38 (Store.acc (76112%num) (ActualRegisterLane.lane_store view))) = Some w1) in E1.
 have Eq1 := Some_inj E1. subst w1.
 change (Store.acc (80965%num) (ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 38 38 (Store.acc (76112%num) (ActualRegisterLane.lane_store view)))) in S1.
 have [_ [w2 [E2 S2]]] := N2.
 change (Some (extract 0 0 (Store.acc (80965%num) (ActualRegisterLane.lane_store view))) = Some w2) in E2.
 have Eq2 := Some_inj E2. subst w2.
 change (Store.acc (80964%num) (ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (80965%num) (ActualRegisterLane.lane_store view)))) in S2.
 rewrite S1 in S2.
 have [T3 [w3 [E3 S3]]] := N3.
 change (TE.vtyp (80963%num) (ActualFlatEdgeView.view_types view) = Fuint 25) in T3.
 change (Some (if ~~ is_zero (Store.acc (80964%num) (ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false) = Some w3) in E3.
 have Eq3 := Some_inj E3. subst w3.
 change (Store.acc (80963%num) (ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 25)
   (if ~~ is_zero (Store.acc (80964%num) (ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false)) in S3.
 rewrite S2 in S3.
 have PCType : TE.vtyp (76112%num) (ActualFlatEdgeView.view_types view) = Fuint 39.
 { apply DUTALUBitwise64LocalFacts.wire_type. cbn[DUTALUBitwise64Bindings.wires List.In];tauto. }
 have [_ [w4 [E4 S4]]] := N4.
 change (Some (LoFirrtl.ebinop_op Bcat
   (TE.vtyp (80963%num) (ActualFlatEdgeView.view_types view))
   (TE.vtyp (76112%num) (ActualFlatEdgeView.view_types view))
   (Store.acc (80963%num) (ActualRegisterLane.lane_store view))
   (Store.acc (76112%num) (ActualRegisterLane.lane_store view))) = Some w4) in E4.
 rewrite T3 PCType in E4.
 change (Some (cat (Store.acc (76112%num) (ActualRegisterLane.lane_store view))
   (Store.acc (80963%num) (ActualRegisterLane.lane_store view))) = Some w4) in E4.
 have Eq4 := Some_inj E4. subst w4.
 cbn [LoFirrtl.type_of_fexpr] in S4. rewrite T3 PCType in S4.
 change (Store.acc (80962%num) (ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
   (cat (Store.acc (76112%num) (ActualRegisterLane.lane_store view))
        (Store.acc (80963%num) (ActualRegisterLane.lane_store view)))) in S4.
 rewrite S3 in S4. exact S4.
Qed.

Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma link_two:
 Store.acc 80958%num(ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (RFLinkPC.pc_sign_extension39(Store.acc 76112%num(ActualRegisterLane.lane_store view)))(from_nat 2 2)).
Proof.
 have PCType:=type64 view 80962%num(or_introl Logic.eq_refl).
 have AddEq:=RFIndexed.equation view 26 80961%num _ Logic.eq_refl Logic.eq_refl.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ AddEq Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite PCType in TA,Add. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 have TailEq:=RFIndexed.equation view 27 80958%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ TailEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 80961%num(ActualRegisterLane.lane_store view))=65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 80958%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 80961%num(ActualRegisterLane.lane_store view))-1)(Store.acc 80961%num(ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65))(extension_in_view choices phase previous inputs states view).
 reflexivity.
Qed.
Definition jump_function (direct:bool):nat:=if direct then 88 else 90.
(* The length signal selects PC + 2. *)
Theorem selected_output direct:
 Store.acc 76115%num(ActualRegisterLane.lane_store view)=from_nat 7(jump_function direct) ->
 Store.acc 80960%num(ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 76393%num(ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (RFLinkPC.pc_sign_extension39(Store.acc 76112%num(ActualRegisterLane.lane_store view)))(from_nat 2 2)).
Proof.
 move=>Selected Short.
 have Node:=RFIndexed.equation view 14 80852%num _ Logic.eq_refl Logic.eq_refl.
 have[_[word[Value Sink]]]:=Node.
 change(Some(extract 4 4(Store.acc 76115%num(ActualRegisterLane.lane_store view)))=Some word)in Value.
 have Same:=Some_inj Value. subst word.
 change(Store.acc 80852%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 4 4(Store.acc 76115%num(ActualRegisterLane.lane_store view))))in Sink.
 have Control:Store.acc 80852%num(ActualRegisterLane.lane_store view)=[::true].
 { rewrite Sink Selected. destruct direct;reflexivity. }
 have Outer:=DUTALUBitwise64LocalOutput.mux_value view 80783%num 80852%num 80957%num 80956%num true
  ltac:(cbn[DUTALUBitwise64Bindings.statements List.In];tauto)
  ltac:(apply DUTALUBitwise64LocalFacts.type64;cbn[DUTALUBitwise64Bindings.targets64 List.In];tauto)
  ltac:(apply DUTALUBitwise64LocalFacts.type65;cbn[DUTALUBitwise64Bindings.targets65 List.In];tauto)Control.
 have MuxEq:=RFIndexed.equation view 15 80957%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Mux]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ MuxEq Logic.eq_refl.
 have TL:=type64 view 80959%num(or_intror(or_introl Logic.eq_refl)).
 have TR:=type64 view 80958%num(or_intror(or_intror(or_introl Logic.eq_refl))).
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64(@Eref VarOrder.T 80960%num)(@Eref VarOrder.T 80959%num)(@Eref VarOrder.T 80958%num)_ _ TL TR)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Short in Mux.
 cbn[LoFirrtl.type_of_fexpr]in Mux. rewrite TL TR maxnn in Mux.
 have Width:size(Store.acc 80957%num(ActualRegisterLane.lane_store view))=64 by rewrite Mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(DUTALUBitwise64LocalOutput.output_low view)Outer NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:64<=65)).
 have Keep:low 64(zext 1(Store.acc 80957%num(ActualRegisterLane.lane_store view)))=Store.acc 80957%num(ActualRegisterLane.lane_store view).
 { by rewrite -Width low_zext. }
 rewrite Keep Mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low link_two.
 exact(low_low _ (leqnn 64)).
Qed.
End Actual.
End RFShortPC.
Module RFShortRef.
Import ReferenceJumpLinkArithmetic.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Inductive operation:=JAL|JALR.
Definition add_node op:VarOrder.T:=match op with JAL=>56269%num|JALR=>56234%num end.
Definition tail_node op:VarOrder.T:=match op with JAL=>56267%num|JALR=>56232%num end.
Definition add_position op:=match op with JAL=>4|JALR=>2 end.
Definition tail_position op:=match op with JAL=>3|JALR=>1 end.
Theorem actual_value op:
 Store.acc(tail_node op)(ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (Store.acc 19147%num(ActualRegisterLane.lane_store view))(from_nat 2 2)).
Proof.
 have TP:=inherited_types (RFStorage.snapshot view) _ _ pc_width 19147%num ltac:(by left).
 have AddEq:=RFIndexed.equation view(add_position op)(add_node op)(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 19147%num)(@Econst VarOrder.T(Fuint 2)[::false;true]))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity).
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ AddEq Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite TP in TA,Add. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 have TailEq:=RFIndexed.equation view(tail_position op)(tail_node op)(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T(add_node op)))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity).
 have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ TailEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,Tail. rewrite TA in TT,Tail.
 change(TE.vtyp(tail_node op)(ActualFlatEdgeView.view_types view)=Fuint 64)in TT.
 have Size:size(Store.acc(add_node op)(ActualRegisterLane.lane_store view))=65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc(tail_node op)(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc(add_node op)(ActualRegisterLane.lane_store view))-1)(Store.acc(add_node op)(ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)).
 reflexivity.
Qed.
End Actual.
End RFShortRef.
Module RFLink.
Inductive kind := JAL | JALR | ShortA | ShortB.
Definition output (k:kind) : VarOrder.T := match k with
 | JAL => 65334%num
 | JALR => 65185%num
 | ShortA => 56267%num
 | ShortB => 56232%num
 end.
Definition tag (k:kind) : nat := match k with
 | JAL => 88
 | JALR => 90
 | ShortA => 90
 | ShortB => 90
 end.

Definition wide k := match k with JAL | JALR => true | _ => false end.
Definition operands k (s d:Store.t) :=
 Store.acc 19147%num s = RFLinkPC.pc_sign_extension39 (Store.acc 76112%num d) /\
 Store.acc 80960%num d = [::wide k].
Definition accepts := RFPaired.accepts output tag operands.
Theorem checked : RFJoint.proved accepts.
Proof.
 apply (RFPaired.checked output tag operands).
 move=> choices p0 old0 inp0 s0 p1 old1 inp1 s1 d r k Code [X Y].
 destruct k; cbn [output wide tag] in Y,Code |- *.
 - have T := ReferenceJumpLinkArithmetic.actual_value r ReferenceJumpLinkArithmetic.JAL.
   cbn [ReferenceJumpLinkArithmetic.result_node] in T.
   by rewrite T (DUTJumpLinkPCValue.selected_output d true Code Y) X.
 - have T := ReferenceJumpLinkArithmetic.actual_value r ReferenceJumpLinkArithmetic.JALR.
   cbn [ReferenceJumpLinkArithmetic.result_node] in T.
   by rewrite T (DUTJumpLinkPCValue.selected_output d false Code Y) X.
 - have T := RFShortRef.actual_value r RFShortRef.JAL.
   cbn [RFShortRef.tail_node] in T.
   by rewrite T (RFShortPC.selected_output d false Code Y) X.
 - have T := RFShortRef.actual_value r RFShortRef.JALR.
   cbn [RFShortRef.tail_node] in T.
   by rewrite T (RFShortPC.selected_output d false Code Y) X.
Qed.

Definition rules := RFJoint.union RFCompare.rules accepts.
Lemma verified : RFJoint.proved rules.
Proof. exact (RFJoint.combine _ _ RFCompare.verified checked). Qed.
Definition supported choices samples result :=
 forall e, List.In e lanes -> RFJoint.obligation rules e choices samples result.
Theorem generated_nonzero_gprs choices samples result :
 generated_lo_run choices samples = Some result ->
 supported choices samples result ->
 RFIMC.nonzero_gprs choices samples result.
Proof. exact (RFJointAssertions.all_registers rules verified choices samples result). Qed.
End RFLink.
Print Assumptions RFLink.generated_nonzero_gprs.
Module RFUpperNodes.
Definition nodes : seq C.stmt := [::lo_module_0_stmt_49416;lo_module_0_stmt_49417].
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
End RFUpperNodes.
Module RFUpper.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module A := RFArithmetic.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Section Actual.
Context {choices phase previous inputs states}(view:edge_view choices phase previous inputs states).
Lemma lui :
 Store.acc 65513%num (lane_store view)=low 64(LoFirrtl.addB_ext
 (Store.acc 52564%num (lane_store view))(from_nat 1 0)).
Proof.
 have TP := RFShift64.wide_type view 52564%num ltac:(cbn [RFShift64.sources List.In];tauto).
 have AddEq:=RFIndexed.equation view 13 65725%num _ Logic.eq_refl Logic.eq_refl.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ AddEq Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite TP in TA,Add. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 have TailEq:=RFIndexed.equation view 11 65512%num _ Logic.eq_refl Logic.eq_refl.
 have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ TailEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,Tail. rewrite TA in TT,Tail.
 change(TE.vtyp 65512%num(ActualFlatEdgeView.view_types view)=Fuint 64)in TT.
 have Size:size(Store.acc 65725%num(ActualRegisterLane.lane_store view))=65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 65512%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 65725%num(ActualRegisterLane.lane_store view))-1)(Store.acc 65725%num(ActualRegisterLane.lane_store view))))in Tail.
 have ResultEq:=RFIndexed.equation view 12 65513%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Result]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ResultEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Result. rewrite TT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Result.
 rewrite Result Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)).
 reflexivity.
Qed.

Lemma cli : Store.acc 56099%num (lane_store view)=low 64 (Store.acc 52564%num (lane_store view)).
Proof.
 have TP:= RFShift64.wide_type view 52564%num ltac:(cbn [RFShift64.sources List.In];tauto).
 have Eq:= RFIndexed.equation view 0 56099%num _ Logic.eq_refl Logic.eq_refl.
 exact (proj2 (ReferenceComparisonArithmetic.uint_alias choices phase [::] _ _ _ _ Eq TP)).
Qed.
Lemma cmv : Store.acc 54941%num (lane_store view)=low 64 (Store.acc 50550%num (lane_store view)).
Proof.
 have TP:= RFShift64.wide_type view 50550%num ltac:(cbn [RFShift64.sources List.In];tauto).
 have Eq:= RFUpperNodes.equation view 0 54942%num _ Logic.eq_refl Logic.eq_refl.
 have [T V] := ReferenceComparisonArithmetic.uint_alias choices phase [::] _ _ _ _ Eq TP.
 have E:= RFUpperNodes.equation view 1 54941%num _ Logic.eq_refl Logic.eq_refl.
 have [_ W] := ReferenceComparisonArithmetic.uint_alias choices phase [::] _ _ _ _ E T.
 by rewrite W V low_low.
Qed.
End Actual.
Definition auipc := A.Family A.AddOp 65441%num 65440%num 65442%num 52564%num 19147%num 74839%num 11602%num.
Lemma member : List.In auipc A.families.
Proof. unfold A.families. do 20 right. by left. Qed.
Inductive kind := LUI | CLI | CMV | AUIPC.
Definition output (k:kind) : VarOrder.T := match k with
 | LUI => 65513%num
 | CLI => 56099%num
 | CMV => 54941%num
 | AUIPC => 65441%num
 end.

Definition lhs k s := match k with AUIPC => low 64 (Store.acc 11602%num s) | _ => zeros 64 end.
Definition rhs k s := match k with
 | AUIPC => low 64 (Store.acc 74839%num s)
 | CMV => Store.acc 50550%num s
 | _ => Store.acc 52564%num s end.
Inductive accepts e s prev past : Prop :=
 | commit k origin :
   selected e s = Some (output k) -> wrote (index e) prev = true ->
   owner past = Some origin -> Store.acc 8279%num prev = from_nat 3 0 ->
   Store.acc 76115%num origin = from_nat 7 64 ->
   ((Store.acc 76117%num origin = lhs k s /\ Store.acc 76116%num origin = rhs k s) \/
    (Store.acc 76116%num origin = lhs k s /\ Store.acc 76117%num origin = rhs k s)) ->
   accepts e s prev past.
Lemma commute x y : A.evaluate A.AddOp x y = A.evaluate A.AddOp y x.
Proof.
 rewrite !RFAdd.evaluate_add. apply to_Zpos_inj_ss;first by rewrite !size_low.
 by rewrite !dut_add64_modular_value Z.add_comm.
Qed.
Lemma plus_zero x : A.evaluate A.AddOp x (zeros 64) = low 64 x.
Proof.
 rewrite RFAdd.evaluate_add. apply to_Zpos_inj_ss;first by rewrite !size_low.
 by rewrite dut_add64_modular_value to_Zpos_zeros Z.add_0_r -to_Zpos_mod_pow2.
Qed.
Theorem checked : RFJoint.proved accepts.
Proof.
 move=> choices initial xs states e prev past phase sample final v Log Event.
 destruct Event as [k origin Sel Hit Own Unit Op Match].
 have Data:=RFPaired.from_lane _ _ _ _ _ _ _ AluLane Log Own Unit.
 have Results:=List.Forall_inv_tail (RFALU.results _ _ _ _ _ Log).
 have Value:=RFALU.origin_result _ _ Results Own A.AddOp Logic.eq_refl Op.
 rewrite ref_select Sel local_write Hit Data. cbn [commit_port]. rewrite Value.
 have Route : A.evaluate A.AddOp (Store.acc 76117%num origin) (Store.acc 76116%num origin) =
    A.evaluate A.AddOp (rhs k (lane_store v)) (lhs k (lane_store v)).
 { destruct Match as [[L R]|[L R]]; rewrite L R; first apply commute. reflexivity. }
 rewrite Route. destruct k; cbn [output rhs lhs].
 - rewrite (lui v) plus_zero. f_equal. apply to_Zpos_inj_ss;first by rewrite !size_low.
   rewrite dut_add64_modular_value -to_Zpos_mod_pow2. have Z0:to_Zpos(from_nat 1 0)=0%Z by reflexivity. rewrite Z0. by rewrite Z.add_0_r.
 - by rewrite (cli v) plus_zero.
 - by rewrite (cmv v) plus_zero.
 - have T:=A.actual_data (RFStorage.snapshot v) auipc member.
   change (low 64 (Store.acc 65441%num (lane_store v)) =
    low 64 (A.evaluate A.AddOp (C.fit (Fuint 64) (Store.acc 74839%num (lane_store v)))
                                (C.fit (Fuint 64) (Store.acc 11602%num (lane_store v))))) in T.
   by rewrite T !P.fit_uint_low.
Qed.

Definition rules := RFJoint.union RFLink.rules accepts.
Lemma verified : RFJoint.proved rules.
Proof. exact (RFJoint.combine _ _ RFLink.verified checked). Qed.
Definition supported choices samples result :=
 forall e, List.In e lanes -> RFJoint.obligation rules e choices samples result.
Theorem generated_nonzero_gprs choices samples result :
 generated_lo_run choices samples = Some result ->
 supported choices samples result ->
 RFIMC.nonzero_gprs choices samples result.
Proof. exact (RFJointAssertions.all_registers rules verified choices samples result). Qed.
End RFUpper.
Print Assumptions RFUpper.generated_nonzero_gprs.
