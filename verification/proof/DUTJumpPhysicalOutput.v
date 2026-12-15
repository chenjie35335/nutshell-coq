From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTJumpLinkPCValue ReferenceImmediateMuxSemantics DUTALUBitwise64LocalOutput DUTALUBitwise64LocalFacts.
Module DUTJumpPhysicalOutput.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem normal32_selector:
 extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 Store.acc 45745%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Bits.
 have N0:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,67)45782%num _ Logic.eq_refl Logic.eq_refl.
 have[T0[word[Eval Sink]]]:=N0.
 change(TE.vtyp 45782%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2)in T0.
 change(Some(extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some word)in Eval.
 have Same:=Some_inj Eval. subst word.
 change(Store.acc 45782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Sink.
 rewrite Bits in Sink.
 have N1:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,68)45570%num _ Logic.eq_refl Logic.eq_refl.
 have[T1 Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N1 Logic.eq_refl.
 change(TE.vtyp 45570%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T1.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite T0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Sink in Value.
 change(Store.acc 45570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Value.
 have N2:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,101)45745%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Result]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N2 Logic.eq_refl.
 rewrite value_binary in Result. cbn[LoFirrtl.type_of_fexpr]in Result.
 rewrite T1 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Value in Result. exact Result.
Qed.
Theorem branch_bit:
 extract 4 4(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true] ->
 Store.acc 45637%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Bit.
 have Node:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,42)45637%num _ Logic.eq_refl Logic.eq_refl.
 have[_[word[Value Sink]]]:=Node.
 change(Some(extract 4 4(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some word)in Value.
 have Same:=Some_inj Value. subst word.
 change(Store.acc 45637%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 4 4(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Sink.
 rewrite Bit in Sink. exact Sink.
Qed.
(* Includes actual call/ret function92/94 as well as jal/jalr88/90.
   No restriction on instruction rd/rs1 is introduced. *)
Theorem actual_link:
 extract 4 4(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true] ->
 extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 Store.acc 41695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (CommitPCContract.CommitPCContract.pc_sign_extension39(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 3 4)).
Proof.
 move=>Function Bits. have Control:=branch_bit Function. have Normal32:=normal32_selector Bits.
 have Outer:=DUTALUBitwise64LocalOutput.DUTALUBitwise64LocalOutput.mux_value view 45568%num 45637%num 45742%num 45741%num true
  ltac:(cbn[NutProof.DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.statements List.In];tauto)
  ltac:(apply NutProof.DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.type64;cbn[NutProof.DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.targets64 List.In];tauto)
  ltac:(apply NutProof.DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.type65;cbn[NutProof.DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.targets65 List.In];tauto)Control.
 have MuxEq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,114)45742%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Mux]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ MuxEq Logic.eq_refl.
 have TL:=NutProof.DUTJumpLinkPCValue.DUTJumpLinkPCValue.type64 view 45744%num(or_intror(or_introl Logic.eq_refl)).
 have TR:=NutProof.DUTJumpLinkPCValue.DUTJumpLinkPCValue.type64 view 45743%num(or_intror(or_intror(or_introl Logic.eq_refl))).
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64(@Eref VarOrder.T 45745%num)(@Eref VarOrder.T 45744%num)(@Eref VarOrder.T 45743%num)_ _ TL TR)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Normal32 in Mux.
 cbn[LoFirrtl.type_of_fexpr]in Mux. rewrite TL TR maxnn in Mux.
 have Width:size(Store.acc 45742%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite Mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(DUTALUBitwise64LocalOutput.DUTALUBitwise64LocalOutput.output_low view)Outer NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:64<=65)).
 have Keep:low 64(zext 1(Store.acc 45742%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=Store.acc 45742%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite -Width low_zext. }
 rewrite Keep Mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (NutProof.DUTJumpLinkPCValue.DUTJumpLinkPCValue.link_four view).
 exact(low_low _ (leqnn 64)).
Qed.
End Actual.
Print Assumptions actual_link.
End DUTJumpPhysicalOutput.
