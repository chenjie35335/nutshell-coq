From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseTraceInduction RFPhaseADDSupportedLocalStep RFPhaseBitwiseNormalLocalStep RFPhaseCSRZeroLocalStep MemoryStoreOwnerRFPhaseHold RFPhasePlainZeroLocalStep.
Module RFPhaseMixedTrace.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.



Definition instruction_case (before after:Store.t):Prop:=
 (is_zero(Store.acc 33834%num after)=false /\
 (Store.acc 7879%num before=from_nat 3 0 \/Store.acc 15936%num after=from_nat 5 0)) \/
 (exists f,ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true /\
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)after)=false /\
 Store.acc 7879%num before=from_nat 3 0) \/
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num after) \/
 (exists op,List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations /\
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num after) /\
 Store.acc 15936%num after=from_nat 5 0) \/
 (extract 1 0(Store.acc 9773%num after)=[::true;true] /\
 extract 11 7(Store.acc 9773%num after)=zeros 5).
Definition allowed (_:nat)(before after:Store.t):Prop:=
 is_zero(Store.acc 1297%num after)=false \/is_zero(Store.acc 9772%num after)=true \/instruction_case before after.
Theorem active_handler choices:RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof.
 move=>k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset Policy Previous.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have Current:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k.+1 s1 _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Current)_(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after).
 change(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))= ~~is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)))in Valid.
 rewrite Slot /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied in Valid.
 have Active:is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false.
 { destruct(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));[discriminate Valid|reflexivity]. }
 destruct Policy as[BadReset|[Idle|Cases]];[rewrite Reset in BadReset;discriminate|rewrite Active in Idle;discriminate|].
 destruct Cases as[[Add Unit]|[[f[Ordinary[Bit Unit]]]|[Store|[[op[Class[Pattern Zero]]]|[LowTwo ZeroRD]]]]].
 - exact(RFPhaseADDSupportedLocalStep.RFPhaseADDSupportedLocalStep.supported_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Add Reset Unit Previous).
 - exact(RFPhaseBitwiseNormalLocalStep.RFPhaseBitwiseNormalLocalStep.normal_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner f Evaluate Slot Ordinary Bit Reset Unit Previous).
 - have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
   have Clear:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
   { have Gate:=Slot. change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Gate.
     rewrite CheckerReset in Gate. destruct(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity. discriminate Gate. }
   have RefReset:is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=true by rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)Reset.
   exact(MemoryStoreOwnerRFPhaseHold.MemoryStoreOwnerRFPhaseHold.observed_store_phase_hold choices k older i0 s0 i1 s1 tokens stores before after History Evaluate RefReset Store(Previous Clear)).
 - exact(RFPhaseCSRZeroLocalStep.RFPhaseCSRZeroLocalStep.zero_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Class Pattern Reset Zero Previous).
 - exact(RFPhasePlainZeroLocalStep.RFPhasePlainZeroLocalStep.zero_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Active Reset LowTwo ZeroRD Previous).
Qed.
Theorem supported_relation choices k states tokens stores events(History:ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History ->
 forall older inputs(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states),
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Proof. exact(RFPhaseTraceInduction.RFPhaseTraceInduction.ledger_phase_relation choices allowed(active_handler choices)k states tokens stores events History). Qed.
Print Assumptions active_handler.
Print Assumptions supported_relation.
End RFPhaseMixedTrace.
