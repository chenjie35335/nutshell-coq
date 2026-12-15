From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendDecoderSourceLedger FrontendCFPairOwner FrontendBranchIndexOwnerHistory DUTQueueFrontendCapture.
Module FrontendDecoderEnqueueSource.

   

Theorem selected_entry choices initial whole current entry last origins items sources position:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->
 QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input0 ->
 exists id capture,entry=Some(id,capture) /\
 id<NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current /\ NutProof.DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id capture /\
 Store.acc 3387%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num capture) /\
 Store.acc 3386%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num capture) /\
 Store.acc 3354%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num capture).
Proof.
 move=>Flow Selected.
 have[Front Decoder]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Flow.
 have[Pipeline _]:=NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow_facts _ _ _ _ _ _ Front.
 have Pointers:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts _ _ _ _ _ _ Decoder.
 have Selected0:=DUTQueueFrontendCapture.DUTQueueFrontendCapture.input0_selected _ _ _ Selected.
 have[v0[v1[r0[r1[flush[Input[Output Rest]]]]]]]:=DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.actual_control _ _ _ _ _(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Pointers.
 have Arb:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 3334%num(Fuint 1)[::v0]Output ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have Valid:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 2223%num(Fuint 1)[::v0]Input ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier List.In];tauto).
 rewrite(proj2 Arb)in Selected0. destruct v0;last discriminate Selected0.
 have[Occupied Word]:=NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history_correspondence _ _ _ _ Pipeline _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
 have Route:=DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.input_valid(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 rewrite Occupied(proj2 Valid)in Route.
 destruct entry as[[id capture]|];last discriminate Route.
 have[Earlier Event]:=NutProof.DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.origin_has_capture _ _ _ _ Pipeline id capture Logic.eq_refl.
 have[_[_[PC Prediction]]]:=FrontendCFPairOwner.FrontendCFPairOwner.same_entry_pair _ _ _ _ _ _(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)id capture Pipeline Logic.eq_refl.
 have[_[_ Branch]]:=FrontendBranchIndexOwnerHistory.FrontendBranchIndexOwnerHistory.same_entry_ibf_pc _ _ _ _ _ _(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)id capture Pipeline Logic.eq_refl.
 exists id,capture. exact(conj Logic.eq_refl(conj Earlier(conj Event(conj PC(conj Prediction Branch))))).
Qed.
Print Assumptions selected_entry.
End FrontendDecoderEnqueueSource.
