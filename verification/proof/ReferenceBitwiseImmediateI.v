From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts ReferenceAddPathTypeMembers.
From NutProof Require ReferenceBitwiseImmediatePaths ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics ImmediateExtensionSemantics.
Module ReferenceBitwiseImmediateI.
Lemma fit_extension word : size word= 12 -> LoCircuit.LoCircuit.fit(Fuint 64)(sext 52 word)=sext 52 word.
Proof. intro Width. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_sext Width. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma reference_value position sink source width :
 reference_type_position_statement position=@Snode VarOrder.T sink(@Eref VarOrder.T source) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp source(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Same Valid SourceType.
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Same Valid.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Eq (erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite SourceType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
Lemma enabled_value position sink source width :
 reference_type_position_statement position=@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T 9772%num)(@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint width)(nseq width false))) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp source(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Same Valid SourceType Enabled.
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Same Valid.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Eq (erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite SourceType maxnn in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Nat.max_id Enabled subnn zext0 in Value. exact Value.
Qed.
Lemma payload_width : size(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 12.
Proof.
 rewrite(reference_value (191,62) 39490%num 40073%num 12 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40073%num (erefl true))).
 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma leaf_39480 : Store.acc 39480%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (196,71) 39506%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 39506%num 39507%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 39506%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39507%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 39490%num (erefl true).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (196,72) 39480%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39480%num (@Eref VarOrder.T 39506%num)(@Eref VarOrder.T 39490%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth payload_width EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39507%num 39508%num 0 0 (196,70) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39508%num 39490%num 11 11 (196,69) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ payload_width).
Qed.
Lemma leaf_39482 : Store.acc 39482%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (196,75) 39503%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 39503%num 39504%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 39503%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39504%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 39490%num (erefl true).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (196,76) 39482%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39482%num (@Eref VarOrder.T 39503%num)(@Eref VarOrder.T 39490%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth payload_width EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39504%num 39505%num 0 0 (196,74) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39505%num 39490%num 11 11 (196,73) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ payload_width).
Qed.
Lemma leaf_39484 : Store.acc 39484%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (196,79) 39500%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 39500%num 39501%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 39500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39501%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 39490%num (erefl true).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (196,80) 39484%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39484%num (@Eref VarOrder.T 39500%num)(@Eref VarOrder.T 39490%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth payload_width EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39501%num 39502%num 0 0 (196,78) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39502%num 39490%num 11 11 (196,77) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ payload_width).
Qed.
Definition immediate f := match f with ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3|ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4|ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5=>true|_=>false end.
Theorem actual_immediate f : immediate f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(extract 31 20(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 destruct f;cbn[immediate];intro Supported;try discriminate Supported;intro Active.
 - have [Valid[_ Instruction]]:=ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.active_instruction ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 view Active.
   have Payload:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.selected12_F3 view Active.
   have Raw:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.selected64_F3 view Active.
   have Alias:=reference_value (191,62) 39490%num 40073%num 12 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40073%num (erefl true)).
   have Gate:=enabled_value (191,61) 40073%num 40074%num 12 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40074%num (erefl true)) Valid.
   rewrite Gate Payload ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _) in Alias.
   rewrite(reference_value (197,35) 23896%num 39351%num 64 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39351%num (erefl true))) (enabled_value (197,34) 39351%num 39352%num 64 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39352%num (erefl true)) Valid) Raw leaf_39480 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (fit_extension _ payload_width) Alias Instruction (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 31 20 32 _ (erefl true)).
   reflexivity.
 - have [Valid[_ Instruction]]:=ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.active_instruction ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 view Active.
   have Payload:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.selected12_F4 view Active.
   have Raw:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.selected64_F4 view Active.
   have Alias:=reference_value (191,62) 39490%num 40073%num 12 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40073%num (erefl true)).
   have Gate:=enabled_value (191,61) 40073%num 40074%num 12 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40074%num (erefl true)) Valid.
   rewrite Gate Payload ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _) in Alias.
   rewrite(reference_value (197,35) 23896%num 39351%num 64 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39351%num (erefl true))) (enabled_value (197,34) 39351%num 39352%num 64 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39352%num (erefl true)) Valid) Raw leaf_39482 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (fit_extension _ payload_width) Alias Instruction (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 31 20 32 _ (erefl true)).
   reflexivity.
 - have [Valid[_ Instruction]]:=ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.active_instruction ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 view Active.
   have Payload:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.selected12_F5 view Active.
   have Raw:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.selected64_F5 view Active.
   have Alias:=reference_value (191,62) 39490%num 40073%num 12 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40073%num (erefl true)).
   have Gate:=enabled_value (191,61) 40073%num 40074%num 12 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40074%num (erefl true)) Valid.
   rewrite Gate Payload ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _) in Alias.
   rewrite(reference_value (197,35) 23896%num 39351%num 64 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39351%num (erefl true))) (enabled_value (197,34) 39351%num 39352%num 64 (erefl _) (erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39352%num (erefl true)) Valid) Raw leaf_39484 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (fit_extension _ payload_width) Alias Instruction (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 31 20 32 _ (erefl true)).
   reflexivity.
Qed.
End Actual.
Print Assumptions actual_immediate.
End ReferenceBitwiseImmediateI.
