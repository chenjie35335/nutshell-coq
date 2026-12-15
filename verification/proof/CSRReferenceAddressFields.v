From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require CSROperand2Address CSRReferenceDestination ReferenceCSRGuardExclusion ReferenceBitwiseImmediateI ReferenceBitwiseImmediatePaths ReferenceMscratchReadTypes.
Module CSRReferenceAddressFields.









Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type12 id : id \in ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12=true ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12.
Proof. move=>Member. apply(ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma payload_width : size(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 12.
Proof. exact(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.payload_width view). Qed.
Lemma excluded_zero op id:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 id \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets=true ->id!=ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard op ->is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Class Pattern Member Different.
 rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.family_excludes op view Class Pattern id(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member)Different). reflexivity.
Qed.
Lemma leaf_39356 : Store.acc 39356%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,69) 40067%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 40067%num 40068%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 40067%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 40068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 39490%num (erefl true).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,70) 39356%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39356%num (@Eref VarOrder.T 40067%num)(@Eref VarOrder.T 39490%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth payload_width EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40068%num 40069%num 0 0 (191,68) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40069%num 39490%num 11 11 (191,67) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ payload_width).
Qed.
Lemma leaf_39358 : Store.acc 39358%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,73) 40064%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 40064%num 40065%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 40064%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 40065%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 39490%num (erefl true).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,74) 39358%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39358%num (@Eref VarOrder.T 40064%num)(@Eref VarOrder.T 39490%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth payload_width EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40065%num 40066%num 0 0 (191,72) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40066%num 39490%num 11 11 (191,71) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ payload_width).
Qed.
Lemma leaf_39360 : Store.acc 39360%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,77) 40061%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 40061%num 40062%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 40061%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 40062%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 39490%num (erefl true).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,78) 39360%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39360%num (@Eref VarOrder.T 40061%num)(@Eref VarOrder.T 39490%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth payload_width EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40062%num 40063%num 0 0 (191,76) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40063%num 39490%num 11 11 (191,75) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ payload_width).
Qed.
Lemma leaf_39362 : Store.acc 39362%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,81) 40058%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 40058%num 40059%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 40058%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 40059%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 39490%num (erefl true).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,82) 39362%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39362%num (@Eref VarOrder.T 40058%num)(@Eref VarOrder.T 39490%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth payload_width EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40059%num 40060%num 0 0 (191,80) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40060%num 39490%num 11 11 (191,79) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ payload_width).
Qed.
Lemma leaf_39364 : Store.acc 39364%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,85) 40055%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 40055%num 40056%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 40055%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 40056%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 39490%num (erefl true).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,86) 39364%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39364%num (@Eref VarOrder.T 40055%num)(@Eref VarOrder.T 39490%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth payload_width EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40056%num 40057%num 0 0 (191,84) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40057%num 39490%num 11 11 (191,83) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ payload_width).
Qed.
Lemma leaf_39366 : Store.acc 39366%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,89) 40052%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 40052%num 40053%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 40052%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 40053%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 39490%num (erefl true).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,90) 39366%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39366%num (@Eref VarOrder.T 40052%num)(@Eref VarOrder.T 39490%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth payload_width EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40053%num 40054%num 0 0 (191,88) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40054%num 39490%num 11 11 (191,87) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ payload_width).
Qed.
Definition selected_payload_leaf op:VarOrder.T:=match op with |1=>40088%num|2=>40086%num|3=>40084%num|5=>40082%num|6=>40080%num|7=>40078%num|_=>0%num end.
Lemma selected_payload op:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 40074%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 12)(Store.acc(selected_payload_leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Class Pattern. have Saved:=Class.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In]in Class.
 destruct Class as[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];try contradiction;subst op.
 - have Z15269:=excluded_zero 1 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,60) 40074%num 15269%num 40076%num 40075%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40076%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40075%num(erefl true))(erefl _)(erefl _)Z15269).
   have Z15276:=excluded_zero 1 15276%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,59) 40075%num 15276%num 40078%num 40077%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40078%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40077%num(erefl true))(erefl _)(erefl _)Z15276).
   have Z16207:=excluded_zero 1 16207%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,58) 40077%num 16207%num 40080%num 40079%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40080%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40079%num(erefl true))(erefl _)(erefl _)Z16207).
   have Z17133:=excluded_zero 1 17133%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,57) 40079%num 17133%num 40082%num 40081%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40082%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40081%num(erefl true))(erefl _)(erefl _)Z17133).
   have Z18066:=excluded_zero 1 18066%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,56) 40081%num 18066%num 40084%num 40083%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40084%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40083%num(erefl true))(erefl _)(erefl _)Z18066).
   have Z18992:=excluded_zero 1 18992%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,55) 40083%num 18992%num 40086%num 40085%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40086%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40085%num(erefl true))(erefl _)(erefl _)Z18992).
   have Active:is_zero(Store.acc 19917%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 1 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (191,54) 40085%num 19917%num 40088%num 40087%num 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40088%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40087%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - have Z15269:=excluded_zero 2 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,60) 40074%num 15269%num 40076%num 40075%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40076%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40075%num(erefl true))(erefl _)(erefl _)Z15269).
   have Z15276:=excluded_zero 2 15276%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,59) 40075%num 15276%num 40078%num 40077%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40078%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40077%num(erefl true))(erefl _)(erefl _)Z15276).
   have Z16207:=excluded_zero 2 16207%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,58) 40077%num 16207%num 40080%num 40079%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40080%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40079%num(erefl true))(erefl _)(erefl _)Z16207).
   have Z17133:=excluded_zero 2 17133%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,57) 40079%num 17133%num 40082%num 40081%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40082%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40081%num(erefl true))(erefl _)(erefl _)Z17133).
   have Z18066:=excluded_zero 2 18066%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,56) 40081%num 18066%num 40084%num 40083%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40084%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40083%num(erefl true))(erefl _)(erefl _)Z18066).
   have Active:is_zero(Store.acc 18992%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 2 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (191,55) 40083%num 18992%num 40086%num 40085%num 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40086%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40085%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - have Z15269:=excluded_zero 3 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,60) 40074%num 15269%num 40076%num 40075%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40076%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40075%num(erefl true))(erefl _)(erefl _)Z15269).
   have Z15276:=excluded_zero 3 15276%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,59) 40075%num 15276%num 40078%num 40077%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40078%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40077%num(erefl true))(erefl _)(erefl _)Z15276).
   have Z16207:=excluded_zero 3 16207%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,58) 40077%num 16207%num 40080%num 40079%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40080%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40079%num(erefl true))(erefl _)(erefl _)Z16207).
   have Z17133:=excluded_zero 3 17133%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,57) 40079%num 17133%num 40082%num 40081%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40082%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40081%num(erefl true))(erefl _)(erefl _)Z17133).
   have Active:is_zero(Store.acc 18066%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 3 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (191,56) 40081%num 18066%num 40084%num 40083%num 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40084%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40083%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - have Z15269:=excluded_zero 5 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,60) 40074%num 15269%num 40076%num 40075%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40076%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40075%num(erefl true))(erefl _)(erefl _)Z15269).
   have Z15276:=excluded_zero 5 15276%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,59) 40075%num 15276%num 40078%num 40077%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40078%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40077%num(erefl true))(erefl _)(erefl _)Z15276).
   have Z16207:=excluded_zero 5 16207%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,58) 40077%num 16207%num 40080%num 40079%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40080%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40079%num(erefl true))(erefl _)(erefl _)Z16207).
   have Active:is_zero(Store.acc 17133%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 5 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (191,57) 40079%num 17133%num 40082%num 40081%num 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40082%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40081%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - have Z15269:=excluded_zero 6 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,60) 40074%num 15269%num 40076%num 40075%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40076%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40075%num(erefl true))(erefl _)(erefl _)Z15269).
   have Z15276:=excluded_zero 6 15276%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,59) 40075%num 15276%num 40078%num 40077%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40078%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40077%num(erefl true))(erefl _)(erefl _)Z15276).
   have Active:is_zero(Store.acc 16207%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 6 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (191,58) 40077%num 16207%num 40080%num 40079%num 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40080%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40079%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - have Z15269:=excluded_zero 7 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,60) 40074%num 15269%num 40076%num 40075%num 12 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40076%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40075%num(erefl true))(erefl _)(erefl _)Z15269).
   have Active:is_zero(Store.acc 15276%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 7 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (191,59) 40075%num 15276%num 40078%num 40077%num 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40078%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40077%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Definition selected_immediate_leaf op:VarOrder.T:=match op with |1=>39366%num|2=>39364%num|3=>39362%num|5=>39360%num|6=>39358%num|7=>39356%num|_=>0%num end.
Lemma selected_immediate op:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(selected_immediate_leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Class Pattern. have Saved:=Class.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In]in Class.
 destruct Class as[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];try contradiction;subst op.
 - have Z15269:=excluded_zero 1 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,33) 39352%num 15269%num 39354%num 39353%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39354%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39353%num(erefl true))(erefl _)(erefl _)Z15269).
   have Z15276:=excluded_zero 1 15276%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,32) 39353%num 15276%num 39356%num 39355%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39356%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39355%num(erefl true))(erefl _)(erefl _)Z15276).
   have Z16207:=excluded_zero 1 16207%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,31) 39355%num 16207%num 39358%num 39357%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39358%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39357%num(erefl true))(erefl _)(erefl _)Z16207).
   have Z17133:=excluded_zero 1 17133%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,30) 39357%num 17133%num 39360%num 39359%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39360%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39359%num(erefl true))(erefl _)(erefl _)Z17133).
   have Z18066:=excluded_zero 1 18066%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,29) 39359%num 18066%num 39362%num 39361%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39362%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39361%num(erefl true))(erefl _)(erefl _)Z18066).
   have Z18992:=excluded_zero 1 18992%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,28) 39361%num 18992%num 39364%num 39363%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39364%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39363%num(erefl true))(erefl _)(erefl _)Z18992).
   have Active:is_zero(Store.acc 19917%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 1 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (197,27) 39363%num 19917%num 39366%num 39365%num 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39366%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39365%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - have Z15269:=excluded_zero 2 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,33) 39352%num 15269%num 39354%num 39353%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39354%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39353%num(erefl true))(erefl _)(erefl _)Z15269).
   have Z15276:=excluded_zero 2 15276%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,32) 39353%num 15276%num 39356%num 39355%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39356%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39355%num(erefl true))(erefl _)(erefl _)Z15276).
   have Z16207:=excluded_zero 2 16207%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,31) 39355%num 16207%num 39358%num 39357%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39358%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39357%num(erefl true))(erefl _)(erefl _)Z16207).
   have Z17133:=excluded_zero 2 17133%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,30) 39357%num 17133%num 39360%num 39359%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39360%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39359%num(erefl true))(erefl _)(erefl _)Z17133).
   have Z18066:=excluded_zero 2 18066%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,29) 39359%num 18066%num 39362%num 39361%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39362%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39361%num(erefl true))(erefl _)(erefl _)Z18066).
   have Active:is_zero(Store.acc 18992%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 2 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (197,28) 39361%num 18992%num 39364%num 39363%num 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39364%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39363%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - have Z15269:=excluded_zero 3 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,33) 39352%num 15269%num 39354%num 39353%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39354%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39353%num(erefl true))(erefl _)(erefl _)Z15269).
   have Z15276:=excluded_zero 3 15276%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,32) 39353%num 15276%num 39356%num 39355%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39356%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39355%num(erefl true))(erefl _)(erefl _)Z15276).
   have Z16207:=excluded_zero 3 16207%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,31) 39355%num 16207%num 39358%num 39357%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39358%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39357%num(erefl true))(erefl _)(erefl _)Z16207).
   have Z17133:=excluded_zero 3 17133%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,30) 39357%num 17133%num 39360%num 39359%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39360%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39359%num(erefl true))(erefl _)(erefl _)Z17133).
   have Active:is_zero(Store.acc 18066%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 3 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (197,29) 39359%num 18066%num 39362%num 39361%num 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39362%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39361%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - have Z15269:=excluded_zero 5 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,33) 39352%num 15269%num 39354%num 39353%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39354%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39353%num(erefl true))(erefl _)(erefl _)Z15269).
   have Z15276:=excluded_zero 5 15276%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,32) 39353%num 15276%num 39356%num 39355%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39356%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39355%num(erefl true))(erefl _)(erefl _)Z15276).
   have Z16207:=excluded_zero 5 16207%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,31) 39355%num 16207%num 39358%num 39357%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39358%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39357%num(erefl true))(erefl _)(erefl _)Z16207).
   have Active:is_zero(Store.acc 17133%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 5 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (197,30) 39357%num 17133%num 39360%num 39359%num 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39360%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39359%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - have Z15269:=excluded_zero 6 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,33) 39352%num 15269%num 39354%num 39353%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39354%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39353%num(erefl true))(erefl _)(erefl _)Z15269).
   have Z15276:=excluded_zero 6 15276%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,32) 39353%num 15276%num 39356%num 39355%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39356%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39355%num(erefl true))(erefl _)(erefl _)Z15276).
   have Active:is_zero(Store.acc 16207%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 6 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (197,31) 39355%num 16207%num 39358%num 39357%num 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39358%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39357%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - have Z15269:=excluded_zero 7 15269%num Saved Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,33) 39352%num 15269%num 39354%num 39353%num 64 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39354%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39353%num(erefl true))(erefl _)(erefl _)Z15269).
   have Active:is_zero(Store.acc 15276%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 7 view Saved Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (197,32) 39353%num 15276%num 39356%num 39355%num 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39356%num(erefl true))(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39355%num(erefl true)) Active).
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma actual_payload op:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Class Pattern. have[Valid _]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction view op Class Pattern.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(191,62)39490%num 40073%num 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40073%num(erefl true)))
 (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(191,61)40073%num 40074%num 12(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40074%num(erefl true))Valid)(selected_payload op Class Pattern).
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In]in Class. destruct Class as[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];try contradiction;subst op;
 cbn[selected_payload_leaf].
 - rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40088%num 14936%num 31 20(190,119)(erefl _)(erefl true)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _).
 - rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40086%num 14936%num 31 20(190,118)(erefl _)(erefl true)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _).
 - rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40084%num 14936%num 31 20(190,117)(erefl _)(erefl true)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _).
 - rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40082%num 14936%num 31 20(190,116)(erefl _)(erefl true)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _).
 - rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40080%num 14936%num 31 20(190,115)(erefl _)(erefl true)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _).
 - rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40078%num 14936%num 31 20(190,114)(erefl _)(erefl true)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _).
Qed.
Lemma actual_immediate_low op:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->low 12(Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=extract 31 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Class Pattern. have[Valid _]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction view op Class Pattern.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(197,35)23896%num 39351%num 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39351%num(erefl true)))
 (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(197,34)39351%num 39352%num 64(erefl _)(erefl true)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39352%num(erefl true))Valid)(selected_immediate op Class Pattern) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (erefl true:12<=64)).
 have Keep:=Class. cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In]in Class. destruct Class as[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];try contradiction;subst op;
 cbn[selected_immediate_leaf].
 - rewrite leaf_39366 /sext(@low_size_cat _ _ _ payload_width). exact(actual_payload 1 Keep Pattern).
 - rewrite leaf_39364 /sext(@low_size_cat _ _ _ payload_width). exact(actual_payload 2 Keep Pattern).
 - rewrite leaf_39362 /sext(@low_size_cat _ _ _ payload_width). exact(actual_payload 3 Keep Pattern).
 - rewrite leaf_39360 /sext(@low_size_cat _ _ _ payload_width). exact(actual_payload 5 Keep Pattern).
 - rewrite leaf_39358 /sext(@low_size_cat _ _ _ payload_width). exact(actual_payload 6 Keep Pattern).
 - rewrite leaf_39356 /sext(@low_size_cat _ _ _ payload_width). exact(actual_payload 7 Keep Pattern).
Qed.
Lemma address_tree op:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 35935%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 12(Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Class Pattern.
 have E35937:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 35937%num 23896%num 11 0(227,4)(erefl _)(erefl true).
 rewrite CSROperand2Address.CSROperand2Address.extract_low0 in E35937.
 have E35939:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 35939%num 23896%num 11 0(227,5)(erefl _)(erefl true).
 rewrite CSROperand2Address.CSROperand2Address.extract_low0 in E35939.
 have E35941:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 35941%num 23896%num 11 0(227,6)(erefl _)(erefl true).
 rewrite CSROperand2Address.CSROperand2Address.extract_low0 in E35941.
 have E35943:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 35943%num 23896%num 11 0(227,7)(erefl _)(erefl true).
 rewrite CSROperand2Address.CSROperand2Address.extract_low0 in E35943.
 have E35945:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 35945%num 23896%num 11 0(227,8)(erefl _)(erefl true).
 rewrite CSROperand2Address.CSROperand2Address.extract_low0 in E35945.
 have E35946:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 35946%num 23896%num 11 0(227,9)(erefl _)(erefl true).
 rewrite CSROperand2Address.CSROperand2Address.extract_low0 in E35946.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In]in Class. destruct Class as[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];try contradiction;subst op.
 - have Off:=excluded_zero 1 15276%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,15) 35935%num 15276%num 35937%num 35936%num 12 12(erefl _)(erefl true)(type12 35937%num(erefl true))(type12 35936%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Off:=excluded_zero 1 16207%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,14) 35936%num 16207%num 35939%num 35938%num 12 12(erefl _)(erefl true)(type12 35939%num(erefl true))(type12 35938%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Off:=excluded_zero 1 17133%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,13) 35938%num 17133%num 35941%num 35940%num 12 12(erefl _)(erefl true)(type12 35941%num(erefl true))(type12 35940%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Off:=excluded_zero 1 18066%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,12) 35940%num 18066%num 35943%num 35942%num 12 12(erefl _)(erefl true)(type12 35943%num(erefl true))(type12 35942%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Off:=excluded_zero 1 18992%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,11) 35942%num 18992%num 35945%num 35944%num 12 12(erefl _)(erefl true)(type12 35945%num(erefl true))(type12 35944%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Active:is_zero(Store.acc 19917%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 1 view ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern).
   have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (227,10) 35944%num _(erefl _)(erefl true).
   have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 35944%num _ Eq(erefl true).
   cbn[LoFirrtl.type_of_fexpr]in Value. rewrite(type12 35946%num(erefl true))maxnn ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
   cbn[LoFirrtl.type_of_fexpr]in Value. rewrite(type12 35946%num(erefl true))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Nat.max_id Active subnn zext0 E35946 in Value.
   rewrite Value !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 12)). reflexivity.
 - have Off:=excluded_zero 2 15276%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,15) 35935%num 15276%num 35937%num 35936%num 12 12(erefl _)(erefl true)(type12 35937%num(erefl true))(type12 35936%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Off:=excluded_zero 2 16207%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,14) 35936%num 16207%num 35939%num 35938%num 12 12(erefl _)(erefl true)(type12 35939%num(erefl true))(type12 35938%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Off:=excluded_zero 2 17133%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,13) 35938%num 17133%num 35941%num 35940%num 12 12(erefl _)(erefl true)(type12 35941%num(erefl true))(type12 35940%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Off:=excluded_zero 2 18066%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,12) 35940%num 18066%num 35943%num 35942%num 12 12(erefl _)(erefl true)(type12 35943%num(erefl true))(type12 35942%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Active:is_zero(Store.acc 18992%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 2 view ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (227,11) 35942%num 18992%num 35945%num 35944%num 12(erefl _)(erefl true)(type12 35945%num(erefl true))(type12 35944%num(erefl true)) Active)E35945 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 12)). reflexivity.
 - have Off:=excluded_zero 3 15276%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,15) 35935%num 15276%num 35937%num 35936%num 12 12(erefl _)(erefl true)(type12 35937%num(erefl true))(type12 35936%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Off:=excluded_zero 3 16207%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,14) 35936%num 16207%num 35939%num 35938%num 12 12(erefl _)(erefl true)(type12 35939%num(erefl true))(type12 35938%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Off:=excluded_zero 3 17133%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,13) 35938%num 17133%num 35941%num 35940%num 12 12(erefl _)(erefl true)(type12 35941%num(erefl true))(type12 35940%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Active:is_zero(Store.acc 18066%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 3 view ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (227,12) 35940%num 18066%num 35943%num 35942%num 12(erefl _)(erefl true)(type12 35943%num(erefl true))(type12 35942%num(erefl true)) Active)E35943 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 12)). reflexivity.
 - have Off:=excluded_zero 5 15276%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,15) 35935%num 15276%num 35937%num 35936%num 12 12(erefl _)(erefl true)(type12 35937%num(erefl true))(type12 35936%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Off:=excluded_zero 5 16207%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,14) 35936%num 16207%num 35939%num 35938%num 12 12(erefl _)(erefl true)(type12 35939%num(erefl true))(type12 35938%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Active:is_zero(Store.acc 17133%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 5 view ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (227,13) 35938%num 17133%num 35941%num 35940%num 12(erefl _)(erefl true)(type12 35941%num(erefl true))(type12 35940%num(erefl true)) Active)E35941 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 12)). reflexivity.
 - have Off:=excluded_zero 6 15276%num ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern(erefl true)(erefl true).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (227,15) 35935%num 15276%num 35937%num 35936%num 12 12(erefl _)(erefl true)(type12 35937%num(erefl true))(type12 35936%num(erefl true))(erefl _)(erefl _)Off). clear Off.
   have Active:is_zero(Store.acc 16207%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 6 view ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (227,14) 35936%num 16207%num 35939%num 35938%num 12(erefl _)(erefl true)(type12 35939%num(erefl true))(type12 35938%num(erefl true)) Active)E35939 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 12)). reflexivity.
 - have Active:is_zero(Store.acc 15276%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard_true 7 view ltac:(cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto)Pattern).
   rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (227,15) 35935%num 15276%num 35937%num 35936%num 12(erefl _)(erefl true)(type12 35937%num(erefl true))(type12 35936%num(erefl true)) Active)E35937 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 12)). reflexivity.
Qed.
Theorem actual_address op:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 15513%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Class Pattern. have[Valid _]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction view op Class Pattern.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(227,17)15513%num 35934%num 12(erefl _)(erefl true)(type12 35934%num(erefl true)))
 (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(227,16)35934%num 35935%num 12(erefl _)(erefl true)(type12 35935%num(erefl true))Valid)(address_tree op Class Pattern)(actual_immediate_low op Class Pattern).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _).
Qed.
End Actual.
Print Assumptions actual_payload.
Print Assumptions actual_immediate_low.
Print Assumptions actual_address.
End CSRReferenceAddressFields.
