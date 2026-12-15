From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts DUTAdd64Cone TypeFlowCertificates.
From NutProof Require CommitPCContract ReferenceImmediateMuxSemantics DUTALUBitwise64LocalOutput DUTALUBitwise64LocalFacts.
Module DUTJumpLinkPCValue.






Definition extra64:seq VarOrder.T:=[::45752%num;45744%num;45743%num].
Lemma extra64_certificate:check_type_targets extra64(Fuint 64)(propagate_node_types NutProof.DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.type_nodes(frontier_type_table NutProof.DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.type_frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma type64 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id extra64 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Nodes]:=NutProof.DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.type_facts view.
 exact(checked_type_targets_sound NutProof.DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.type_frontier NutProof.DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.type_nodes extra64(Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Frontier Nodes extra64_certificate id Member).
Qed.
Lemma extension_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (45752%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 CommitPCContract.CommitPCContract.pc_sign_extension39 (Store.acc (41614%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have N1:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,102)45755%num _ Logic.eq_refl Logic.eq_refl.
 have N2:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,103)45754%num _ Logic.eq_refl Logic.eq_refl.
 have N3:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,104)45753%num _ Logic.eq_refl Logic.eq_refl.
 have N4:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,105)45752%num _ Logic.eq_refl Logic.eq_refl.
 have [_ [w1 [E1 S1]]] := N1.
 change (Some (extract 38 38 (Store.acc (41614%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w1) in E1.
 have Eq1 := Some_inj E1. subst w1.
 change (Store.acc (45755%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 38 38 (Store.acc (41614%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in S1.
 have [_ [w2 [E2 S2]]] := N2.
 change (Some (extract 0 0 (Store.acc (45755%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w2) in E2.
 have Eq2 := Some_inj E2. subst w2.
 change (Store.acc (45754%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (45755%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in S2.
 rewrite S1 in S2.
 have [T3 [w3 [E3 S3]]] := N3.
 change (TE.vtyp (45753%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 25) in T3.
 change (Some (if ~~ is_zero (Store.acc (45754%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false) = Some w3) in E3.
 have Eq3 := Some_inj E3. subst w3.
 change (Store.acc (45753%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 25)
   (if ~~ is_zero (Store.acc (45754%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false)) in S3.
 rewrite S2 in S3.
 have PCType : TE.vtyp (41614%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 39.
 { apply DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.wire_type. cbn[DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.wires List.In];tauto. }
 have [_ [w4 [E4 S4]]] := N4.
 change (Some (LoFirrtl.ebinop_op Bcat
   (TE.vtyp (45753%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))
   (TE.vtyp (41614%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))
   (Store.acc (45753%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   (Store.acc (41614%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w4) in E4.
 rewrite T3 PCType in E4.
 change (Some (cat (Store.acc (41614%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   (Store.acc (45753%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w4) in E4.
 have Eq4 := Some_inj E4. subst w4.
 cbn [LoFirrtl.type_of_fexpr] in S4. rewrite T3 PCType in S4.
 change (Store.acc (45752%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
   (cat (Store.acc (41614%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
        (Store.acc (45753%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in S4.
 rewrite S3 in S4. exact S4.
Qed.

Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma link_four:
 Store.acc 45744%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (CommitPCContract.CommitPCContract.pc_sign_extension39(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 3 4)).
Proof.
 have PCType:=type64 view 45752%num(or_introl Logic.eq_refl).
 have AddEq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,106)45751%num _ Logic.eq_refl Logic.eq_refl.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ AddEq Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite PCType in TA,Add. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 have TailEq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,107)45744%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ TailEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 45751%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 45744%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 45751%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 45751%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65))(extension_in_view choices phase previous inputs states view).
 reflexivity.
Qed.
Definition jump_function (direct:bool):nat:=if direct then 88 else 90.
(* Physical instruction-length selector remains explicit here; it is not a
   PC/result equality and is later recovered from the selected 32-bit word. *)
Theorem selected_output direct:
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(jump_function direct) ->
 Store.acc 45745%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 41695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (CommitPCContract.CommitPCContract.pc_sign_extension39(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 3 4)).
Proof.
 move=>Selected Normal32.
 have Node:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,42)45637%num _ Logic.eq_refl Logic.eq_refl.
 have[_[word[Value Sink]]]:=Node.
 change(Some(extract 4 4(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some word)in Value.
 have Same:=Some_inj Value. subst word.
 change(Store.acc 45637%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 4 4(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Sink.
 have Control:Store.acc 45637%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite Sink Selected. destruct direct;reflexivity. }
 have Outer:=DUTALUBitwise64LocalOutput.DUTALUBitwise64LocalOutput.mux_value view 45568%num 45637%num 45742%num 45741%num true
  ltac:(cbn[NutProof.DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.statements List.In];tauto)
  ltac:(apply NutProof.DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.type64;cbn[NutProof.DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.targets64 List.In];tauto)
  ltac:(apply NutProof.DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.type65;cbn[NutProof.DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.targets65 List.In];tauto)Control.
 have MuxEq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,114)45742%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Mux]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ MuxEq Logic.eq_refl.
 have TL:=type64 view 45744%num(or_intror(or_introl Logic.eq_refl)).
 have TR:=type64 view 45743%num(or_intror(or_intror(or_introl Logic.eq_refl))).
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64(@Eref VarOrder.T 45745%num)(@Eref VarOrder.T 45744%num)(@Eref VarOrder.T 45743%num)_ _ TL TR)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Normal32 in Mux.
 cbn[LoFirrtl.type_of_fexpr]in Mux. rewrite TL TR maxnn in Mux.
 have Width:size(Store.acc 45742%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite Mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(DUTALUBitwise64LocalOutput.DUTALUBitwise64LocalOutput.output_low view)Outer NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:64<=65)).
 have Keep:low 64(zext 1(Store.acc 45742%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=Store.acc 45742%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite -Width low_zext. }
 rewrite Keep Mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low link_four.
 exact(low_low _ (leqnn 64)).
Qed.
End Actual.
Print Assumptions selected_output.
End DUTJumpLinkPCValue.
