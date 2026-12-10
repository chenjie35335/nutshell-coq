From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseImmediateBindings ReferenceImmediateMuxSemantics ReferenceBitwiseGuardExclusion ReferenceRFStandardSourceLeaves.
From NutProof Require ReferenceCAddiwGuardExclusion ReferenceCAddiwSelection ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics ImmediateExtensionSemantics DUTImmediatePayloadFormats.
Module ReferenceCAddiwImmediate.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type64 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets64=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type64 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma type12 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets12=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type12 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma type6 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets6=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type6 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma excluded_zero f id : ReferenceCAddiwGuardExclusion.ReferenceCAddiwGuardExclusion.ordinary f=true ->
 is_zero(Store.acc(ReferenceCAddiwGuardExclusion.ReferenceCAddiwGuardExclusion.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 id \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets=true ->
 id != ReferenceCAddiwGuardExclusion.ReferenceCAddiwGuardExclusion.guard f ->
 is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Ordinary Active Member Different.
 have Zero:=ReferenceCAddiwGuardExclusion.ReferenceCAddiwGuardExclusion.family_excludes f view Ordinary Active id (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member) Different.
 by rewrite Zero.
Qed.
Lemma selected64 :
 is_zero(Store.acc 23817%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 39376%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Active.
 have Z15269:=excluded_zero tt 15269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,33) 39352%num 15269%num 39354%num 39353%num 64 64 (erefl _) (erefl true) (type64 39354%num (erefl true)) (type64 39353%num (erefl true)) (erefl _) (erefl _) Z15269).
 have Z15276:=excluded_zero tt 15276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,32) 39353%num 15276%num 39356%num 39355%num 64 64 (erefl _) (erefl true) (type64 39356%num (erefl true)) (type64 39355%num (erefl true)) (erefl _) (erefl _) Z15276).
 have Z16207:=excluded_zero tt 16207%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,31) 39355%num 16207%num 39358%num 39357%num 64 64 (erefl _) (erefl true) (type64 39358%num (erefl true)) (type64 39357%num (erefl true)) (erefl _) (erefl _) Z16207).
 have Z17133:=excluded_zero tt 17133%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,30) 39357%num 17133%num 39360%num 39359%num 64 64 (erefl _) (erefl true) (type64 39360%num (erefl true)) (type64 39359%num (erefl true)) (erefl _) (erefl _) Z17133).
 have Z18066:=excluded_zero tt 18066%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,29) 39359%num 18066%num 39362%num 39361%num 64 64 (erefl _) (erefl true) (type64 39362%num (erefl true)) (type64 39361%num (erefl true)) (erefl _) (erefl _) Z18066).
 have Z18992:=excluded_zero tt 18992%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,28) 39361%num 18992%num 39364%num 39363%num 64 64 (erefl _) (erefl true) (type64 39364%num (erefl true)) (type64 39363%num (erefl true)) (erefl _) (erefl _) Z18992).
 have Z19917:=excluded_zero tt 19917%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,27) 39363%num 19917%num 39366%num 39365%num 64 64 (erefl _) (erefl true) (type64 39366%num (erefl true)) (type64 39365%num (erefl true)) (erefl _) (erefl _) Z19917).
 have Z20856:=excluded_zero tt 20856%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,26) 39365%num 20856%num 39368%num 39367%num 64 64 (erefl _) (erefl true) (type64 39368%num (erefl true)) (type64 39367%num (erefl true)) (erefl _) (erefl _) Z20856).
 have Z20863:=excluded_zero tt 20863%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,25) 39367%num 20863%num 39370%num 39369%num 64 64 (erefl _) (erefl true) (type64 39370%num (erefl true)) (type64 39369%num (erefl true)) (erefl _) (erefl _) Z20863).
 have Z20870:=excluded_zero tt 20870%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,24) 39369%num 20870%num 39372%num 39371%num 64 64 (erefl _) (erefl true) (type64 39372%num (erefl true)) (type64 39371%num (erefl true)) (erefl _) (erefl _) Z20870).
 have Z21070:=excluded_zero tt 21070%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,23) 39371%num 21070%num 39374%num 39373%num 64 64 (erefl _) (erefl true) (type64 39374%num (erefl true)) (type64 39373%num (erefl true)) (erefl _) (erefl _) Z21070).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (197,22)39373%num 23817%num 39376%num 39375%num 64(erefl _)(erefl true)(type64 39376%num(erefl true))(type64 39375%num(erefl true))Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity. Qed.
Lemma leaf_value : Store.acc 39376%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 58(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have [T40039 E40039]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 40039%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,107)40039%num _ (erefl _)(erefl true)).
 have W40039:size(Store.acc 40039%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E40039 size_extract.
 have [T40038 E40038]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 40038%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,108)40038%num _ (erefl _)(erefl true)).
 have W40038:size(Store.acc 40038%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E40038 size_extract.
 have [T40036 E40036]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 40036%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,110)40036%num _ (erefl _)(erefl true)).
 have W40036:size(Store.acc 40036%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E40036 size_extract.
 have [T40035 E40035]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 40035%num 14936%num 4 4 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,112)40035%num _ (erefl _)(erefl true)).
 have W40035:size(Store.acc 40035%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E40035 size_extract.
 have [T40034 E40034]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 40034%num 14936%num 3 3 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,113)40034%num _ (erefl _)(erefl true)).
 have W40034:size(Store.acc 40034%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E40034 size_extract.
 have [T40032 E40032]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 40032%num 14936%num 2 2 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,115)40032%num _ (erefl _)(erefl true)).
 have W40032:size(Store.acc 40032%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E40032 size_extract.
 have [T40037 E40037]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 40037%num (@Eref VarOrder.T 40039%num)(@Eref VarOrder.T 40038%num)1 1 _ _ (erefl true)(erefl true)T40039 T40038 (erefl _)(erefl _)W40039 W40038(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,109)40037%num _ (erefl _)(erefl true)).
 have W40037:size(Store.acc 40037%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E40037 size_cat W40038 W40039.
 have [T40031 E40031]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 40031%num (@Eref VarOrder.T 40037%num)(@Eref VarOrder.T 40036%num)2 1 _ _ (erefl true)(erefl true)T40037 T40036 (erefl _)(erefl _)W40037 W40036(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,111)40031%num _ (erefl _)(erefl true)).
 have W40031:size(Store.acc 40031%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E40031 size_cat W40036 W40037.
 have [T40033 E40033]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 40033%num (@Eref VarOrder.T 40035%num)(@Eref VarOrder.T 40034%num)1 1 _ _ (erefl true)(erefl true)T40035 T40034 (erefl _)(erefl _)W40035 W40034(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,114)40033%num _ (erefl _)(erefl true)).
 have W40033:size(Store.acc 40033%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E40033 size_cat W40034 W40035.
 have [T40030 E40030]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 40030%num (@Eref VarOrder.T 40033%num)(@Eref VarOrder.T 40032%num)2 1 _ _ (erefl true)(erefl true)T40033 T40032 (erefl _)(erefl _)W40033 W40032(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,116)40030%num _ (erefl _)(erefl true)).
 have W40030:size(Store.acc 40030%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E40030 size_cat W40032 W40033.
 have [T40026 E40026]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 40026%num (@Eref VarOrder.T 40031%num)(@Eref VarOrder.T 40030%num)3 3 _ _ (erefl true)(erefl true)T40031 T40030 (erefl _)(erefl _)W40031 W40030(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,117)40026%num _ (erefl _)(erefl true)).
 have W40026:size(Store.acc 40026%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 6 by rewrite E40026 size_cat W40030 W40031.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,120) 40027%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 40027%num 40028%num 58(nseq 58 true)(nseq 58 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 40027%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 58.
 { rewrite Padding. destruct(~~is_zero(Store.acc 40028%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=T40026.
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (191,121) 39376%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39376%num (@Eref VarOrder.T 40027%num)(@Eref VarOrder.T 40026%num) 58 6 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth W40026 EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40028%num 40029%num 0 0 (191,119) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40029%num 40026%num 5 5 (191,118) (erefl _) (erefl true)).
 rewrite(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 6 _ W40026).
 rewrite E40026 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E40030 E40031 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E40033 E40037 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E40039 E40038 E40036 E40035 E40034 E40032.
 f_equal.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 13 (destruct word as [|? word];first reflexivity). reflexivity.

Qed.
Theorem actual_immediate : is_zero(Store.acc 23817%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intro Active.
 have [Valid Instruction]:=ReferenceCAddiwSelection.ReferenceCAddiwSelection.active_instruction view Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view (197,35)23896%num 39351%num 64(erefl _)(erefl true)(type64 39351%num(erefl true))) (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view (197,34)39351%num 39352%num 64(erefl _)(erefl true)(type64 39352%num(erefl true))Valid) (selected64 Active) leaf_value !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have Width:size(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))= 6 by rewrite size_cat !size_extract.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 (sext 58(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))) ltac:(by rewrite size_sext Width)).
 rewrite Instruction. reflexivity.
Qed.
End Actual.
Print Assumptions actual_immediate.
End ReferenceCAddiwImmediate.
