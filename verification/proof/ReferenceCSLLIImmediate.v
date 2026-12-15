From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers.
From NutProof Require SLLWArithmeticFacts ReferenceCShiftPayload ReferenceBitwiseImmediateBindings ReferenceImmediateMuxSemantics ReferenceBitwiseGuardExclusion ReferenceRFStandardSourceLeaves.
From NutProof Require ReferenceCSLLIGuardExclusion ReferenceCSLLISelection ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics ImmediateExtensionSemantics DUTImmediatePayloadFormats.
Module ReferenceCSLLIImmediate.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type64 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets64=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type64 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma type12 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets12=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type12 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma type6 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets6=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type6 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma excluded_zero f id : ReferenceCSLLIGuardExclusion.ReferenceCSLLIGuardExclusion.ordinary f=true ->
 is_zero(Store.acc(ReferenceCSLLIGuardExclusion.ReferenceCSLLIGuardExclusion.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 id \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets=true ->
 id != ReferenceCSLLIGuardExclusion.ReferenceCSLLIGuardExclusion.guard f ->
 is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Ordinary Active Member Different.
 have Zero:=ReferenceCSLLIGuardExclusion.ReferenceCSLLIGuardExclusion.family_excludes f view Ordinary Active id (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member) Different.
 by rewrite Zero.
Qed.
Lemma active_six position sink guard left right:
 reference_type_position_statement position=@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 ->
 TE.vtyp right(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 58(Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Same Valid TL TR Active.
 have Node:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Same Valid.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _ Node Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TL TR in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TL TR !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Active in Value.
 exact Value.
Qed.
Lemma selected64 : is_zero(Store.acc 26176%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 58(Store.acc 39392%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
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
 have Z25830:=excluded_zero tt 25830%num Logic.eq_refl Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,17)39383%num 25830%num 39386%num 39385%num 64 64 Logic.eq_refl Logic.eq_refl(type64 39386%num Logic.eq_refl)(type64 39385%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z25830).
 have Z25944:=excluded_zero tt 25944%num Logic.eq_refl Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,16)39385%num 25944%num 39388%num 39387%num 6 64 Logic.eq_refl Logic.eq_refl(type6 39388%num Logic.eq_refl)(type64 39387%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z25944).
 have Z26061:=excluded_zero tt 26061%num Logic.eq_refl Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,15)39387%num 26061%num 39390%num 39389%num 6 64 Logic.eq_refl Logic.eq_refl(type6 39390%num Logic.eq_refl)(type64 39389%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26061).
 rewrite(active_six(197,14)39389%num 26176%num 39392%num 39391%num Logic.eq_refl Logic.eq_refl(type6 39392%num Logic.eq_refl)(type64 39391%num Logic.eq_refl)Active).
 by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem actual_low_six : is_zero(Store.acc 26176%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 low 6(Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li_payload(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid Instruction]:=ReferenceCSLLISelection.ReferenceCSLLISelection.active_instruction view Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(197,35)23896%num 39351%num 64 Logic.eq_refl Logic.eq_refl(type64 39351%num Logic.eq_refl))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(197,34)39351%num 39352%num 64 Logic.eq_refl Logic.eq_refl(type64 39352%num Logic.eq_refl)Valid)(selected64 Active) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;try reflexivity.
 have Payload:=ReferenceCShiftPayload.ReferenceCShiftPayload.cslli_payload view.
 have Width:size(Store.acc 39392%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 6 by rewrite Payload size_cat !size_extract.
 rewrite(SLLWArithmeticFacts.SLLWArithmeticFacts.low_zext_le 6 58 (Store.acc 39392%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ltac:(by rewrite Width))Payload.
 have PW:size(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))= 6 by rewrite size_cat !size_extract.
 rewrite -{1}PW low_size Instruction. reflexivity.
Qed.
End Actual.
Print Assumptions actual_low_six.
End ReferenceCSLLIImmediate.
