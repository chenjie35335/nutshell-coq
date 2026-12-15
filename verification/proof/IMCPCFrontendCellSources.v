From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCPCJointInvariantDraft FrontendDecoderOwnerReached FrontendDecoderPacketSources DUTDecoderFIFOIssueStep.
Module IMCPCFrontendCellSources.
Lemma forall_drop(A:Type)(pred:A->Prop)n:forall xs,List.Forall pred xs ->List.Forall pred(drop n xs).
Proof.
 induction n as[|n IH];move=>xs All;first by rewrite drop0.
 destruct xs as[|x xs];first constructor. inversion All;subst. exact(IH xs H2).
Qed.
Theorem active_packets choices initial whole current origins items:
 DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow choices initial whole current origins items ->List.Forall(fun packet=>packet<>DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared)items.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after origins items Past IH Link Eval];first constructor.
 have[valid[r0[r1[flush[Control Next]]]]]:=DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.link_flow choices initial whole before after origins items Past Link Eval.
 have[_ Contents]:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Next.
 rewrite -Contents/DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.mutation. case Cancel:(~~is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))||flush);first constructor.
 apply List.Forall_app. split;first exact(forall_drop _ _ _ _ IH).
 case Enqueue:(QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)&&valid);last constructor.
 constructor;last constructor. discriminate.
Qed.
Lemma bind_nonowner choices initial whole current owners id capture stage:
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id capture ->IMCCaptureControlFacts.IMCCaptureControlFacts.capturing capture ->Nat.lt id(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current) ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell id capture stage[::])=None ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell id capture stage[::]).
Proof.
 move=>Reached Capture Age Owner.
 unfold IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding. cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes].
 split;first exact Reached. split;first exact Capture. split;first exact Age. split.
 - move=>other At. rewrite Owner in At. discriminate At.
 - by move=>cause Member;inversion Member.
Qed.
Theorem actual_buffered choices initial whole current entry last origins items sources owners id capture:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->entry=Some(id,capture) ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell id capture IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered[::]).
Proof.
 move=>Flow At. have[EntryReached _]:=FrontendDecoderOwnerReached.FrontendDecoderOwnerReached.flow_sources choices initial whole current entry last origins items sources owners Flow.
 have LFlow:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.decoder_flow _ _ _ _ _ _ _ _ _ _ Flow.
 have[Front _]:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ LFlow.
 have[History _]:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow_facts _ _ _ _ _ _ Front.
 have[Age Event]:=DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.origin_has_capture choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)entry History id capture At.
 destruct Event as(older & inputs & states & entry0 & view & Old & Same & Capture).
 apply(bind_nonowner choices initial whole current owners id capture IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered(EntryReached id capture At)Capture);last reflexivity.
 by apply/ltP.
Qed.
Definition decoder_stage(packet:DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin):IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.stage:=match packet with DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared=>IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered|DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue _ _=>IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Decoder enqueue end.
Theorem actual_decoder choices initial whole current entry last origins items sources owners packet:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->List.In packet items ->
 exists id capture,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.decoder_origin sources packet=Some(id,capture) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell id capture(decoder_stage packet)[::]).
Proof.
 move=>Flow Member. have LFlow:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.decoder_flow _ _ _ _ _ _ _ _ _ _ Flow.
 have[_ Decoder]:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ LFlow.
 have All:=active_packets _ _ _ _ _ _ Decoder.
 have Nonclear:packet<>DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared:=proj1(@List.Forall_forall DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin (fun p=>p<>DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared)items)All packet Member. destruct packet as[|enqueue second store];first contradiction.
 have[History Contents]:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Decoder.
 rewrite Contents /QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents in Member.
 apply List.in_map_iff in Member. destruct Member as(i & At & Index).
 have Position:(Nat.modulo(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices current+i)4)<4.
 { apply/ltP. apply Nat.mod_upper_bound. discriminate. }
 have[First[id[capture[Source More]]]]:=FrontendDecoderPacketSources.FrontendDecoderPacketSources.actual_sources _ _ _ _ _ _ _ _ _ LFlow _ enqueue second store Position At.
 have[Age Event]:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.source_capture _ _ _ _ _ _ _ _ _ LFlow enqueue id capture Source.
 have[EnqueueAge _]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture _ _ _ _ History _ enqueue second store Position At.
 have[_[Sources _]]:=FrontendDecoderOwnerReached.FrontendDecoderOwnerReached.flow_sources choices initial whole current entry last origins items sources owners Flow.
 exists id,capture. split;first exact Source.
 destruct Event as(older & inputs & states & entry0 & view & Old & Same & Capture).
 apply(bind_nonowner choices initial whole current owners id capture(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Decoder enqueue)(Sources enqueue id capture Source)Capture);last reflexivity.
 apply Nat.lt_trans with enqueue;by apply/ltP.
Qed.
End IMCPCFrontendCellSources.
