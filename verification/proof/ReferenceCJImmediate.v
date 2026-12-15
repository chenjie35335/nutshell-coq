From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseImmediateBindings ReferenceImmediateMuxSemantics ReferenceBitwiseGuardExclusion ReferenceRFStandardSourceLeaves.
From NutProof Require ReferenceCJImmediatePayload ReferenceInstructionNormalization ReferenceCJumpNextPC ReferenceCJGuardExclusion ReferenceFrontendCControlGuards ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics ImmediateExtensionSemantics DUTImmediatePayloadFormats.
Module ReferenceCJImmediate.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type64 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets64=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type64 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma type12 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets12=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type12 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma type6 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets6=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type6 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma excluded_zero f id : ReferenceCJGuardExclusion.ReferenceCJGuardExclusion.ordinary f=true ->
 is_zero(Store.acc(ReferenceCJGuardExclusion.ReferenceCJGuardExclusion.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 id \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets=true ->
 id != ReferenceCJGuardExclusion.ReferenceCJGuardExclusion.guard f ->
 is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Ordinary Active Member Different.
 have Zero:=ReferenceCJGuardExclusion.ReferenceCJGuardExclusion.family_excludes f view Ordinary Active id (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member) Different.
 by rewrite Zero.
Qed.
Lemma active_instruction:
 is_zero(Store.acc 26832%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\ Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Active.
 have Match:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832 view(ReferenceCJGuardExclusion.ReferenceCJGuardExclusion.ordinary_member tt)Active.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Match. vm_compute in Match. discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. vm_compute in Match. discriminate Match.
Qed.
Lemma selected64:
 is_zero(Store.acc 26832%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 39402%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have Zero:=excluded_zero tt 15269%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,33)39352%num 15269%num 39354%num 39353%num 64 64(erefl _)(erefl true)(type64 39354%num(erefl true))(type64 39353%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 15276%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,32)39353%num 15276%num 39356%num 39355%num 64 64(erefl _)(erefl true)(type64 39356%num(erefl true))(type64 39355%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 16207%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,31)39355%num 16207%num 39358%num 39357%num 64 64(erefl _)(erefl true)(type64 39358%num(erefl true))(type64 39357%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 17133%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,30)39357%num 17133%num 39360%num 39359%num 64 64(erefl _)(erefl true)(type64 39360%num(erefl true))(type64 39359%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 18066%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,29)39359%num 18066%num 39362%num 39361%num 64 64(erefl _)(erefl true)(type64 39362%num(erefl true))(type64 39361%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 18992%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,28)39361%num 18992%num 39364%num 39363%num 64 64(erefl _)(erefl true)(type64 39364%num(erefl true))(type64 39363%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 19917%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,27)39363%num 19917%num 39366%num 39365%num 64 64(erefl _)(erefl true)(type64 39366%num(erefl true))(type64 39365%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 20856%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,26)39365%num 20856%num 39368%num 39367%num 64 64(erefl _)(erefl true)(type64 39368%num(erefl true))(type64 39367%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 20863%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,25)39367%num 20863%num 39370%num 39369%num 64 64(erefl _)(erefl true)(type64 39370%num(erefl true))(type64 39369%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 20870%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,24)39369%num 20870%num 39372%num 39371%num 64 64(erefl _)(erefl true)(type64 39372%num(erefl true))(type64 39371%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 21070%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,23)39371%num 21070%num 39374%num 39373%num 64 64(erefl _)(erefl true)(type64 39374%num(erefl true))(type64 39373%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 23817%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,22)39373%num 23817%num 39376%num 39375%num 64 64(erefl _)(erefl true)(type64 39376%num(erefl true))(type64 39375%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 23905%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,21)39375%num 23905%num 39378%num 39377%num 64 64(erefl _)(erefl true)(type64 39378%num(erefl true))(type64 39377%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 24204%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,20)39377%num 24204%num 39380%num 39379%num 64 64(erefl _)(erefl true)(type64 39380%num(erefl true))(type64 39379%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 24549%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,19)39379%num 24549%num 39382%num 39381%num 64 64(erefl _)(erefl true)(type64 39382%num(erefl true))(type64 39381%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 24778%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,18)39381%num 24778%num 39384%num 39383%num 64 64(erefl _)(erefl true)(type64 39384%num(erefl true))(type64 39383%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 25830%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,17)39383%num 25830%num 39386%num 39385%num 64 64(erefl _)(erefl true)(type64 39386%num(erefl true))(type64 39385%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 25944%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,16)39385%num 25944%num 39388%num 39387%num 6 64(erefl _)(erefl true)(type6 39388%num(erefl true))(type64 39387%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 26061%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,15)39387%num 26061%num 39390%num 39389%num 6 64(erefl _)(erefl true)(type6 39390%num(erefl true))(type64 39389%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 26176%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,14)39389%num 26176%num 39392%num 39391%num 6 64(erefl _)(erefl true)(type6 39392%num(erefl true))(type64 39391%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 26604%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,13)39391%num 26604%num 39394%num 39393%num 64 64(erefl _)(erefl true)(type64 39394%num(erefl true))(type64 39393%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 26682%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,12)39393%num 26682%num 39396%num 39395%num 64 64(erefl _)(erefl true)(type64 39396%num(erefl true))(type64 39395%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 26736%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,11)39395%num 26736%num 39398%num 39397%num 64 64(erefl _)(erefl true)(type64 39398%num(erefl true))(type64 39397%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 have Zero:=excluded_zero tt 26816%num(erefl true)Active(erefl true)(erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,10)39397%num 26816%num 39400%num 39399%num 64 64(erefl _)(erefl true)(type64 39400%num(erefl true))(type64 39399%num(erefl true))(erefl _)(erefl _)Zero).
 clear Zero.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(197,9)39399%num 26832%num 39402%num 39401%num 64(erefl _)(erefl true)(type64 39402%num(erefl true))(type64 39401%num(erefl true))Active).
 by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem actual_immediate:
 is_zero(Store.acc 26832%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(ReferenceCJImmediatePayload.ReferenceCJImmediatePayload.payload_39814(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Active. have[Valid _]:=active_instruction Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(197,35)23896%num 39351%num 64(erefl _)(erefl true)(type64 39351%num(erefl true)))
 (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(197,34)39351%num 39352%num 64(erefl _)(erefl true)(type64 39352%num(erefl true))Valid)(selected64 Active)
 (ReferenceCJImmediatePayload.ReferenceCJImmediatePayload.leaf_value view) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
 by rewrite size_sext ReferenceCJImmediatePayload.ReferenceCJImmediatePayload.width_39814.
Qed.
Theorem actual_next:
 is_zero(Store.acc 26832%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store view))
 (sext 52(ReferenceCJImmediatePayload.ReferenceCJImmediatePayload.payload_39814(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Active Clear. have[Valid _]:=active_instruction Active.
 by rewrite(ReferenceCJumpNextPC.ReferenceCJumpNextPC.cj_next view Active Valid Clear)(actual_immediate Active).
Qed.
End Actual.
End ReferenceCJImmediate.
