From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCLIGuardExclusion CBasicImmediateReferenceSelection ReferenceCAndiImmediate ReferenceBitwiseImmediatePaths.
From NutProof Require ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics ImmediateExtensionSemantics DUTImmediatePayloadFormats.
Module ReferenceCLIImmediate.
Module O:=CBasicImmediateSelection.CBasicImmediateSelection.
Module F:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type64 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets64=true ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(ReferenceCAndiImmediate.ReferenceCAndiImmediate.type64 view id). Qed.
Lemma excluded_zero id:
 is_zero(Store.acc 26604%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 id \in ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.targets=true ->id!=26604%num ->
 is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Active Member Different.
 have Off:=ReferenceCLIGuardExclusion.ReferenceCLIGuardExclusion.family_excludes view Active id(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member)Different.
 by rewrite Off.
Qed.
Lemma selected64:
 is_zero(Store.acc 26604%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 39394%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have Z15269:=excluded_zero 15269%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,33)39352%num 15269%num 39354%num 39353%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39354%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39353%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z15269).
 have Z15276:=excluded_zero 15276%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,32)39353%num 15276%num 39356%num 39355%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39356%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39355%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z15276).
 have Z16207:=excluded_zero 16207%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,31)39355%num 16207%num 39358%num 39357%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39358%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39357%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z16207).
 have Z17133:=excluded_zero 17133%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,30)39357%num 17133%num 39360%num 39359%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39360%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39359%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z17133).
 have Z18066:=excluded_zero 18066%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,29)39359%num 18066%num 39362%num 39361%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39362%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39361%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z18066).
 have Z18992:=excluded_zero 18992%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,28)39361%num 18992%num 39364%num 39363%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39364%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39363%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z18992).
 have Z19917:=excluded_zero 19917%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,27)39363%num 19917%num 39366%num 39365%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39366%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39365%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z19917).
 have Z20856:=excluded_zero 20856%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,26)39365%num 20856%num 39368%num 39367%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39368%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39367%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20856).
 have Z20863:=excluded_zero 20863%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,25)39367%num 20863%num 39370%num 39369%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39370%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39369%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20863).
 have Z20870:=excluded_zero 20870%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,24)39369%num 20870%num 39372%num 39371%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39372%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39371%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20870).
 have Z21070:=excluded_zero 21070%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,23)39371%num 21070%num 39374%num 39373%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39374%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39373%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z21070).
 have Z23817:=excluded_zero 23817%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,22)39373%num 23817%num 39376%num 39375%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39376%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39375%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z23817).
 have Z23905:=excluded_zero 23905%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,21)39375%num 23905%num 39378%num 39377%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39378%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39377%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z23905).
 have Z24204:=excluded_zero 24204%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,20)39377%num 24204%num 39380%num 39379%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39380%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39379%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z24204).
 have Z24549:=excluded_zero 24549%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,19)39379%num 24549%num 39382%num 39381%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39382%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39381%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z24549).
 have Z24778:=excluded_zero 24778%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,18)39381%num 24778%num 39384%num 39383%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39384%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39383%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z24778).
 have Z25830:=excluded_zero 25830%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,17)39383%num 25830%num 39386%num 39385%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39386%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39385%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z25830).
 have Z25944:=excluded_zero 25944%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,16)39385%num 25944%num 39388%num 39387%num 6 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type6 view 39388%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39387%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z25944).
 have Z26061:=excluded_zero 26061%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,15)39387%num 26061%num 39390%num 39389%num 6 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type6 view 39390%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39389%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26061).
 have Z26176:=excluded_zero 26176%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,14)39389%num 26176%num 39392%num 39391%num 6 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type6 view 39392%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39391%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26176).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(197,13)39391%num 26604%num 39394%num 39393%num 64 Logic.eq_refl Logic.eq_refl(type64 39394%num Logic.eq_refl)(type64 39393%num Logic.eq_refl)Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma leaf_value : Store.acc 39394%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 58(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have [T39920 E39920]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39920%num 14936%num 12 12 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,112)39920%num _ (erefl _)(erefl true)).
 have W39920:size(Store.acc 39920%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39920 size_extract.
 have [T39919 E39919]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39919%num 14936%num 6 6 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,113)39919%num _ (erefl _)(erefl true)).
 have W39919:size(Store.acc 39919%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39919 size_extract.
 have [T39917 E39917]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39917%num 14936%num 5 5 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,115)39917%num _ (erefl _)(erefl true)).
 have W39917:size(Store.acc 39917%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39917 size_extract.
 have [T39916 E39916]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39916%num 14936%num 4 4 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,117)39916%num _ (erefl _)(erefl true)).
 have W39916:size(Store.acc 39916%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39916 size_extract.
 have [T39915 E39915]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39915%num 14936%num 3 3 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,118)39915%num _ (erefl _)(erefl true)).
 have W39915:size(Store.acc 39915%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39915 size_extract.
 have [T39913 E39913]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 39913%num 14936%num 2 2 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,120)39913%num _ (erefl _)(erefl true)).
 have W39913:size(Store.acc 39913%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E39913 size_extract.
 have [T39918 E39918]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39918%num (@Eref VarOrder.T 39920%num)(@Eref VarOrder.T 39919%num)1 1 _ _ (erefl true)(erefl true)T39920 T39919 (erefl _)(erefl _)W39920 W39919(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,114)39918%num _ (erefl _)(erefl true)).
 have W39918:size(Store.acc 39918%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E39918 size_cat W39919 W39920.
 have [T39912 E39912]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39912%num (@Eref VarOrder.T 39918%num)(@Eref VarOrder.T 39917%num)2 1 _ _ (erefl true)(erefl true)T39918 T39917 (erefl _)(erefl _)W39918 W39917(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,116)39912%num _ (erefl _)(erefl true)).
 have W39912:size(Store.acc 39912%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E39912 size_cat W39917 W39918.
 have [T39914 E39914]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39914%num (@Eref VarOrder.T 39916%num)(@Eref VarOrder.T 39915%num)1 1 _ _ (erefl true)(erefl true)T39916 T39915 (erefl _)(erefl _)W39916 W39915(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,119)39914%num _ (erefl _)(erefl true)).
 have W39914:size(Store.acc 39914%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite E39914 size_cat W39915 W39916.
 have [T39911 E39911]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39911%num (@Eref VarOrder.T 39914%num)(@Eref VarOrder.T 39913%num)2 1 _ _ (erefl true)(erefl true)T39914 T39913 (erefl _)(erefl _)W39914 W39913(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,121)39911%num _ (erefl _)(erefl true)).
 have W39911:size(Store.acc 39911%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite E39911 size_cat W39913 W39914.
 have [T39907 E39907]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39907%num (@Eref VarOrder.T 39912%num)(@Eref VarOrder.T 39911%num)3 3 _ _ (erefl true)(erefl true)T39912 T39911 (erefl _)(erefl _)W39912 W39911(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,122)39907%num _ (erefl _)(erefl true)).
 have W39907:size(Store.acc 39907%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 6 by rewrite E39907 size_cat W39911 W39912.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,125) 39908%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 39908%num 39909%num 58(nseq 58 true)(nseq 58 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 39908%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 58.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39909%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=T39907.
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (192,126) 39394%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39394%num (@Eref VarOrder.T 39908%num)(@Eref VarOrder.T 39907%num) 58 6 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth W39907 EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39909%num 39910%num 0 0 (192,124) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39910%num 39907%num 5 5 (192,123) (erefl _) (erefl true)).
 rewrite(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 6 _ W39907).
 rewrite E39907 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39911 E39912 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39914 E39918 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E39920 E39919 E39917 E39916 E39915 E39913.
 f_equal.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 13 (destruct word as [|? word];first reflexivity). reflexivity.

Qed.
Theorem actual_immediate : is_zero(Store.acc 26604%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intro Active.
 have [Valid Instruction]:=F.active_instruction view O.CLI Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view (197,35)23896%num 39351%num 64(erefl _)(erefl true)(type64 39351%num(erefl true))) (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view (197,34)39351%num 39352%num 64(erefl _)(erefl true)(type64 39352%num(erefl true))Valid) (selected64 Active) leaf_value !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have Width:size(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))= 6 by rewrite size_cat !size_extract.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 (sext 58(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))) ltac:(by rewrite size_sext Width)).
 rewrite Instruction. reflexivity.
Qed.
End Actual.
End ReferenceCLIImmediate.
