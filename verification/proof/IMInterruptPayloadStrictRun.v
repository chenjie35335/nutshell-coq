From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic RFInitializationBase ActualFlatEdgeView ActualRegisterLane.
From NutProof Require Import IMInterruptEXInitial IMInterruptMaskLocal DUTSoftwareCSRIMStrictRun DUTPMPIMStrictRun FrontendIMStrictJointRun FrontendIMInstructionDomain LoadSynchronizedReceiptExecution ReferenceRFEventReads EXFunctionIssueWitness DUTQueueNoSecondCapture DUTQueuePacketExecution InterruptPayloadQueueOriginInitial InterruptPayloadQueueWrite InterruptPayloadEXHistory InterruptPayloadQueueIssue InterruptPayloadIssueAliases.
Module IMInterruptPayloadStrictRun.













Lemma field16 field:field<12 ->field<16.
Proof. move=>Bound. exact(ltn_trans Bound (erefl true:12<16)). Qed.
Lemma no_second choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall position,QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))<>QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input1.
Proof.
 move=>Execution position.
 have[events Ledger]:=DUTPMPIMStrictRun.DUTPMPIMStrictRun.strict_ledger choices initial whole current records Execution.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events Ledger.
 have[origins[QueueHistory _]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)History.
 exact(DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.history_view_never_input1 choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)origins(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)QueueHistory position).
Qed.
Lemma tail_slot choices reset_sample initial whole current records:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists slot,slot<4 /\ Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 slot.
Proof.
 move=>Init Execution.
 have Prefix:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.strict_prefix choices initial whole current records Execution.
 destruct Prefix as[sample[samples[future[Whole Run]]]].
 have[state[slot[Root[Bound[Encoding Values]]]]]:=DUTQueuePacketExecution.DUTQueuePacketExecution.execute_nonempty_samples_packet_inputs choices reset_sample initial 0 sample samples(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)Init Run.
 have Same:state=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 { rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))in Root. inversion Root;reflexivity. }
 subst state. exists slot. exact(conj Bound Encoding).
Qed.
Theorem queue_zero choices reset_sample initial whole:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall position field,position<4 ->field<12 ->Store.acc(NutProof.InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.source field position)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>position field Position Field.
   exact(InterruptPayloadQueueOriginInitial.InterruptPayloadQueueOriginInitial.first_packet_zero choices reset_inputs initial(firrtl.LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view Init position field Position(field16 field Field)).
 - have MIE:=DUTSoftwareCSRIMStrictRun.DUTSoftwareCSRIMStrictRun.actual_zero choices reset_sample initial whole Initialize Domain before records Past DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE.
   have InputZero:=NutProof.IMInterruptMaskLocal.IMInterruptMaskLocal.decoder_fields_zero(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(NutProof.IMInterruptMaskLocal.IMInterruptMaskLocal.decoder_vector_zero(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)MIE).
   have NoSecond:=no_second choices initial whole before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous]in IH,InputZero,NoSecond|-*.
   move=>position field Position Field.
   rewrite(NutProof.InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.actual_packet_write choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 position Position field(field16 field Field)).
   case Select:(QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)).
   + cbn[NutProof.InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.field_payload]. rewrite(IH position field Position Field). reflexivity.
   + reflexivity.
   + cbn[NutProof.InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.field_payload]. rewrite(InputZero field Field). reflexivity.
   + exfalso. exact(NoSecond position Select).
Qed.
Theorem issue_zero choices reset_sample initial whole:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall field,field<12 ->Store.acc(NutProof.InterruptPayloadEXHistory.InterruptPayloadEXHistory.source field)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>Init Domain current records Execution field Field.
 have[slot[Bound Encoding]]:=tail_slot choices reset_sample initial whole current records Init Execution.
 have Member:List.In field NutProof.InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.fields.
 { destruct field as[|[|[|[|[|[|[|[|[|[|[|[|field]]]]]]]]]]]];try discriminate Field;cbn[NutProof.InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.fields iota List.In];tauto. }
 have Issue:=InterruptPayloadQueueIssue.InterruptPayloadQueueIssue.selected_issue_field(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)field slot Member Bound Encoding.
 have Alias:=InterruptPayloadIssueAliases.InterruptPayloadIssueAliases.actual_alias(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)field(field16 field Field).
 change(Store.acc(NutProof.InterruptPayloadEXHistory.InterruptPayloadEXHistory.source field)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.issue field)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))in Alias.
 rewrite Alias Issue(queue_zero choices reset_sample initial whole Init Domain current records Execution slot field Bound Field). reflexivity.
Qed.
Theorem captured_zero choices reset_sample initial whole:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall field,field<12 ->Store.acc(NutProof.InterruptPayloadEXHistory.InterruptPayloadEXHistory.sink field)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>field Field. exact(IMInterruptEXInitial.IMInterruptEXInitial.first_field_zero choices reset_inputs initial(firrtl.LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view field Init Field).
 - have Issue:=issue_zero choices reset_sample initial whole Initialize Domain before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores]in IH,Issue|-*.
   move=>field Field.
   rewrite(NutProof.InterruptPayloadEXHistory.InterruptPayloadEXHistory.transition choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 field(field16 field Field)).
   case:(is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));[rewrite(IH field Field)|rewrite(Issue field Field)];reflexivity.
Qed.
Theorem raise_intr_zero choices reset_sample initial whole:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc 42657%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof. move=>Init Domain current records Execution. exact(NutProof.IMInterruptMaskLocal.IMInterruptMaskLocal.captured_raise_intr_zero(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(captured_zero choices reset_sample initial whole Init Domain current records Execution)). Qed.
Print Assumptions queue_zero.
Print Assumptions captured_zero.
Print Assumptions raise_intr_zero.
End IMInterruptPayloadStrictRun.
