From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseImmediateBindings ReferenceImmediateMuxSemantics ReferenceBitwiseGuardExclusion ReferenceRFStandardSourceLeaves.
From NutProof Require ReferenceCAndiGuardExclusion ReferenceCAndiInstruction ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics ImmediateExtensionSemantics DUTImmediatePayloadFormats.
Module ReferenceCAndiImmediate.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type64 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets64=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type64 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma type12 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets12=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type12 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma type6 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets6=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type6 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma excluded_zero f id : ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.ordinary f=true ->
 is_zero(Store.acc(ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 id \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets=true ->
 id != ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.guard f ->
 is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Ordinary Active Member Different.
 have Zero:=ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.family_excludes f view Ordinary Active id (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member) Different.
 by rewrite Zero.
Qed.
Lemma selected64 :
 is_zero(Store.acc 25830%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 39386%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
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
 have Z23817:=excluded_zero tt 23817%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,22) 39373%num 23817%num 39376%num 39375%num 64 64 (erefl _) (erefl true) (type64 39376%num (erefl true)) (type64 39375%num (erefl true)) (erefl _) (erefl _) Z23817).
 have Z23905:=excluded_zero tt 23905%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,21) 39375%num 23905%num 39378%num 39377%num 64 64 (erefl _) (erefl true) (type64 39378%num (erefl true)) (type64 39377%num (erefl true)) (erefl _) (erefl _) Z23905).
 have Z24204:=excluded_zero tt 24204%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,20) 39377%num 24204%num 39380%num 39379%num 64 64 (erefl _) (erefl true) (type64 39380%num (erefl true)) (type64 39379%num (erefl true)) (erefl _) (erefl _) Z24204).
 have Z24549:=excluded_zero tt 24549%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,19) 39379%num 24549%num 39382%num 39381%num 64 64 (erefl _) (erefl true) (type64 39382%num (erefl true)) (type64 39381%num (erefl true)) (erefl _) (erefl _) Z24549).
 have Z24778:=excluded_zero tt 24778%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,18) 39381%num 24778%num 39384%num 39383%num 64 64 (erefl _) (erefl true) (type64 39384%num (erefl true)) (type64 39383%num (erefl true)) (erefl _) (erefl _) Z24778).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (197,17)39383%num 25830%num 39386%num 39385%num 64(erefl _)(erefl true)(type64 39386%num(erefl true))(type64 39385%num(erefl true))Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity. Qed.
Lemma leaf_value : Store.acc 39386%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 58(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have [T39978 E39978]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39978%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,48)39978%num _ (erefl _)(erefl true)).
 have W39978:size(Store.acc 39978%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39978 size_extract.
 have [T39977 E39977]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39977%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,49)39977%num _ (erefl _)(erefl true)).
 have W39977:size(Store.acc 39977%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39977 size_extract.
 have [T39975 E39975]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39975%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,51)39975%num _ (erefl _)(erefl true)).
 have W39975:size(Store.acc 39975%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39975 size_extract.
 have [T39974 E39974]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39974%num 14936%num 4 4 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,53)39974%num _ (erefl _)(erefl true)).
 have W39974:size(Store.acc 39974%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39974 size_extract.
 have [T39973 E39973]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39973%num 14936%num 3 3 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,54)39973%num _ (erefl _)(erefl true)).
 have W39973:size(Store.acc 39973%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39973 size_extract.
 have [T39971 E39971]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39971%num 14936%num 2 2 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,56)39971%num _ (erefl _)(erefl true)).
 have W39971:size(Store.acc 39971%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39971 size_extract.
 have [T39976 E39976]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39976%num (@Eref VarOrder.T 39978%num)(@Eref VarOrder.T 39977%num)1 1 _ _ (erefl true)(erefl true)T39978 T39977 (erefl _)(erefl _)W39978 W39977(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,50)39976%num _ (erefl _)(erefl true)).
 have W39976:size(Store.acc 39976%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E39976 size_cat W39977 W39978.
 have [T39970 E39970]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39970%num (@Eref VarOrder.T 39976%num)(@Eref VarOrder.T 39975%num)2 1 _ _ (erefl true)(erefl true)T39976 T39975 (erefl _)(erefl _)W39976 W39975(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,52)39970%num _ (erefl _)(erefl true)).
 have W39970:size(Store.acc 39970%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E39970 size_cat W39975 W39976.
 have [T39972 E39972]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39972%num (@Eref VarOrder.T 39974%num)(@Eref VarOrder.T 39973%num)1 1 _ _ (erefl true)(erefl true)T39974 T39973 (erefl _)(erefl _)W39974 W39973(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,55)39972%num _ (erefl _)(erefl true)).
 have W39972:size(Store.acc 39972%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E39972 size_cat W39973 W39974.
 have [T39969 E39969]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39969%num (@Eref VarOrder.T 39972%num)(@Eref VarOrder.T 39971%num)2 1 _ _ (erefl true)(erefl true)T39972 T39971 (erefl _)(erefl _)W39972 W39971(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,57)39969%num _ (erefl _)(erefl true)).
 have W39969:size(Store.acc 39969%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E39969 size_cat W39971 W39972.
 have [T39965 E39965]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39965%num (@Eref VarOrder.T 39970%num)(@Eref VarOrder.T 39969%num)3 3 _ _ (erefl true)(erefl true)T39970 T39969 (erefl _)(erefl _)W39970 W39969(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,58)39965%num _ (erefl _)(erefl true)).
 have W39965:size(Store.acc 39965%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 6 by rewrite E39965 size_cat W39969 W39970.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,61) 39966%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 39966%num 39967%num 58(nseq 58 true)(nseq 58 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 39966%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 58.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=T39965.
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,62) 39386%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39386%num (@Eref VarOrder.T 39966%num)(@Eref VarOrder.T 39965%num) 58 6 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth W39965 EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39967%num 39968%num 0 0 (192,60) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39968%num 39965%num 5 5 (192,59) (erefl _) (erefl true)).
 rewrite(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 6 _ W39965).
 rewrite E39965 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39969 E39970 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39972 E39976 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39978 E39977 E39975 E39974 E39973 E39971.
 f_equal.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 13 (destruct word as [|? word];first reflexivity). reflexivity.

Qed.
Theorem actual_immediate : is_zero(Store.acc 25830%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intro Active.
 have [Valid [_ Instruction]]:=ReferenceCAndiInstruction.ReferenceCAndiInstruction.active_instruction view Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view (197,35)23896%num 39351%num 64(erefl _)(erefl true)(type64 39351%num(erefl true))) (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view (197,34)39351%num 39352%num 64(erefl _)(erefl true)(type64 39352%num(erefl true))Valid) (selected64 Active) leaf_value !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have Width:size(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))= 6 by rewrite size_cat !size_extract.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 (sext 58(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))) ltac:(by rewrite size_sext Width)).
 rewrite Instruction (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true))(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)). reflexivity.
Qed.
End Actual.
Print Assumptions actual_immediate.
End ReferenceCAndiImmediate.
