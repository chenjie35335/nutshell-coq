From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendDecoderEnqueueSource DUTQueuePacketOriginWitness DUTQueueNoSecondCapture.
Module FrontendDecoderPacketSources.


   


Definition supported(origins:nat->NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin)(sources:nat->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin):Prop:=
 forall position enqueue second store,position<4 ->origins position=NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue second store ->
 second=false /\ exists id capture,sources enqueue=Some(id,capture) /\
 Store.acc 3387%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num capture) /\
 Store.acc 3386%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num capture) /\
 Store.acc 3354%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num capture).
Theorem actual_sources choices initial whole current entry last origins items sources:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->supported origins sources.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources Past IH Link Eval].
 - move=>position enqueue second store Bound At. discriminate At.
 - move=>position enqueue second store Bound At.
   have[_ Decoder]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Past.
   have[History _]:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Decoder.
   unfold NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance in At.
   case Select:(NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))in At.
   + have[First[id[capture[Source[PC[PNPC Branch]]]]]]:=IH position enqueue second store Bound At.
     have[Earlier _]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture _ _ _ _ History position enqueue second store Bound At.
     have Different:Nat.eqb enqueue(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)=false.
     { apply Nat.eqb_neq. move=>Same. rewrite Same ltnn in Earlier. discriminate Earlier. }
     split;first exact First. exists id,capture. unfold NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record. rewrite Different.
     exact(conj Source(conj PC(conj PNPC Branch))).
   + discriminate At.
   + inversion At;subst enqueue second store.
     have[id[capture[Entry[Earlier[Event[PC[PNPC Branch]]]]]]]:=NutProof.FrontendDecoderEnqueueSource.FrontendDecoderEnqueueSource.selected_entry _ _ _ _ _ _ _ _ _ position Past Select.
     split;first reflexivity. exists id,capture. unfold NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record. rewrite Nat.eqb_refl.
     exact(conj Entry(conj PC(conj PNPC Branch))).
   + exfalso. exact(DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.history_view_never_input1 _ _ _ _ _ _ (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)History position Select).
Qed.
Print Assumptions actual_sources.
End FrontendDecoderPacketSources.
