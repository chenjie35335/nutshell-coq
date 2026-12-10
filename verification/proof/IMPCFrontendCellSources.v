From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMPCJointInvariantDraft FrontendDecoderOwnerReached FrontendDecoderPacketSources DUTDecoderFIFOIssueStep.
Module IMPCFrontendCellSources.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module D:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.
Module K:=DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Lemma forall_drop(A:Type)(pred:A->Prop)n:forall xs,List.Forall pred xs ->List.Forall pred(drop n xs).
Proof.
 induction n as[|n IH];move=>xs All;first by rewrite drop0.
 destruct xs as[|x xs];first constructor. inversion All;subst. exact(IH xs H2).
Qed.
Theorem active_packets choices initial whole current origins items:
 D.flow choices initial whole current origins items ->List.Forall(fun packet=>packet<>O.Cleared)items.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after origins items Past IH Link Eval];first constructor.
 have[valid[r0[r1[flush[Control Next]]]]]:=K.link_flow choices initial whole before after origins items Past Link Eval.
 have[_ Contents]:=D.flow_facts _ _ _ _ _ _ Next.
 rewrite -Contents/K.mutation. case Cancel:(~~is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))||flush);first constructor.
 apply List.Forall_app. split;first exact(forall_drop _ _ _ _ IH).
 case Enqueue:(QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(D.head choices before)(D.tail choices before)&&valid);last constructor.
 constructor;last constructor. discriminate.
Qed.
Lemma bind_nonowner choices initial whole current owners id capture stage:
 E.reached choices initial whole id capture ->F.capturing capture ->Nat.lt id(P.cycle choices current) ->
 J.cell_owner(J.CFCell id capture stage[::])=None ->
 J.source_binding choices initial whole current owners(J.CFCell id capture stage[::]).
Proof.
 move=>Reached Capture Age Owner.
 unfold J.source_binding. cbn[J.capture_id J.capture_store J.cell_causes].
 split;first exact Reached. split;first exact Capture. split;first exact Age. split.
 - move=>other At. rewrite Owner in At. discriminate At.
 - by move=>cause Member;inversion Member.
Qed.
Theorem actual_buffered choices initial whole current entry last origins items sources owners id capture:
 G.flow choices initial whole current entry last origins items sources owners ->entry=Some(id,capture) ->
 J.source_binding choices initial whole current owners(J.CFCell id capture J.Buffered[::]).
Proof.
 move=>Flow At. have[EntryReached _]:=FrontendDecoderOwnerReached.FrontendDecoderOwnerReached.flow_sources choices initial whole current entry last origins items sources owners Flow.
 have LFlow:=G.decoder_flow _ _ _ _ _ _ _ _ _ _ Flow.
 have[Front _]:=L.histories _ _ _ _ _ _ _ _ _ LFlow.
 have[History _]:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow_facts _ _ _ _ _ _ Front.
 have[Age Event]:=DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.origin_has_capture choices(P.cycle choices current)(P.states choices current)entry History id capture At.
 destruct Event as(older & inputs & states & entry0 & view & Old & Same & Capture).
 apply(bind_nonowner choices initial whole current owners id capture J.Buffered(EntryReached id capture At)Capture);last reflexivity.
 by apply/ltP.
Qed.
Definition decoder_stage(packet:O.packet_origin):J.stage:=match packet with O.Cleared=>J.Buffered|O.InputPacket enqueue _ _=>J.Decoder enqueue end.
Theorem actual_decoder choices initial whole current entry last origins items sources owners packet:
 G.flow choices initial whole current entry last origins items sources owners ->List.In packet items ->
 exists id capture,J.decoder_origin sources packet=Some(id,capture) /\
 J.source_binding choices initial whole current owners(J.CFCell id capture(decoder_stage packet)[::]).
Proof.
 move=>Flow Member. have LFlow:=G.decoder_flow _ _ _ _ _ _ _ _ _ _ Flow.
 have[_ Decoder]:=L.histories _ _ _ _ _ _ _ _ _ LFlow.
 have All:=active_packets _ _ _ _ _ _ Decoder.
 have Nonclear:packet<>O.Cleared:=proj1(@List.Forall_forall O.packet_origin (fun p=>p<>O.Cleared)items)All packet Member. destruct packet as[|enqueue second store];first contradiction.
 have[History Contents]:=D.flow_facts _ _ _ _ _ _ Decoder.
 rewrite Contents /QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents in Member.
 apply List.in_map_iff in Member. destruct Member as(i & At & Index).
 have Position:(Nat.modulo(D.tail choices current+i)4)<4.
 { apply/ltP. apply Nat.mod_upper_bound. discriminate. }
 have[First[id[capture[Source More]]]]:=FrontendDecoderPacketSources.FrontendDecoderPacketSources.actual_sources _ _ _ _ _ _ _ _ _ LFlow _ enqueue second store Position At.
 have[Age Event]:=L.source_capture _ _ _ _ _ _ _ _ _ LFlow enqueue id capture Source.
 have[EnqueueAge _]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture _ _ _ _ History _ enqueue second store Position At.
 have[_[Sources _]]:=FrontendDecoderOwnerReached.FrontendDecoderOwnerReached.flow_sources choices initial whole current entry last origins items sources owners Flow.
 exists id,capture. split;first exact Source.
 destruct Event as(older & inputs & states & entry0 & view & Old & Same & Capture).
 apply(bind_nonowner choices initial whole current owners id capture(J.Decoder enqueue)(Sources enqueue id capture Source)Capture);last reflexivity.
 apply Nat.lt_trans with enqueue;by apply/ltP.
Qed.
Print Assumptions active_packets.
Print Assumptions actual_buffered.
Print Assumptions actual_decoder.
End IMPCFrontendCellSources.
