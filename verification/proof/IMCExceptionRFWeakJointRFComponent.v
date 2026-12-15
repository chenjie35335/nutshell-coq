From NutProof Require IMCExceptionOrdinaryKnownDispatchPolicy IMCExceptionOrdinarySelectedArithmeticWB IMCExceptionOrdinaryWeakPCWritebackStep IMCExceptionRFActualCompressedRFStep IMCExceptionRFActualOrdinaryAllLoadsLinkStep IMCExceptionRFTurn.
From NutProof Require IMCLegalReferenceActualSelection FrontendIMCStrictJointRun.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualReferenceReset.
From NutProof Require IMWeakPCFrontier IMPCArithmeticCapture IMDispatchWellformed IMActualInstructionDispatch IMActualKnownRFProgress ReferenceIMCActualSelection EXTokenHistoryValidity EXFunctionHistoryRaw.
Module IMCExceptionRFWeakJointRFComponent.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition canonical_writes {choices}(point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=(forall op,
 is_zero(Store.acc(IMPCArithmeticCapture.IMPCArithmeticCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)))=false ->
 Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point))<>zeros 5 ->
 IMWeakPCFrontier.IMWeakPCFrontier.canonical39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)))) /\
 (is_zero(Store.acc(IMCCControlCapture.IMCCControlCapture.guard CControlCaptureDecode.CControlCaptureDecode.O.CJALR)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)))=false ->IMWeakPCFrontier.IMWeakPCFrontier.canonical39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)))).
(* Program boundaries are attached only to actual nonreset observations.
   A final unconsumed WB owner is not tested by its future instruction guard. *)
Definition observed_canonical choices inputs initial:Prop:=forall point records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)point records ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)))=true ->canonical_writes point.
Definition div_admissible choices inputs initial:Prop:=forall point records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)point records ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)))=true ->IMCExceptionOrdinaryKnownDispatchPolicy.IMCExceptionOrdinaryKnownDispatchPolicy.div_boundary(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)).
(* A bank transition needs only the checker operand test of that point.
   A prefix ending before a PC observation never inspects the terminal DIV. *)
Definition div_at {choices} (p:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices) :=
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)))=true ->
 IMCExceptionOrdinaryKnownDispatchPolicy.IMCExceptionOrdinaryKnownDispatchPolicy.div_boundary
   (ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)).
Definition div_until choices inputs initial bound :=
 forall p records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial
   (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p records ->
 Nat.le (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices p) bound ->
 div_at p.
Lemma restrict_div choices inputs initial bound :
 div_admissible choices inputs initial -> div_until choices inputs initial bound.
Proof. move=>All p records Run _. exact(All p records Run). Qed.
Theorem initialize choices reset_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 IMWeakPCFrontier.IMWeakPCFrontier.weak_joint view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens.
Proof. exact(IMWeakPCFrontier.IMWeakPCFrontier.initialize choices reset_inputs initial k inputs states view). Qed.
Theorem actual_next_rf choices inputs initial before after records events:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionRFTurn.IMCExceptionRFTurn.turn choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 IMWeakPCFrontier.IMWeakPCFrontier.weak_joint(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before) ->IMCExceptionOrdinaryKnownDispatchPolicy.IMCExceptionOrdinaryKnownDispatchPolicy.div_boundary(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) ->canonical_writes after ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger Joint DivBoundary Canonical Reset.
 case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after))=>[owner|].
 - pose next_records:=LoadDataReceiptHistory.LoadDataReceiptHistory.advance(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices after)(LoadDataQueueContents.LoadDataQueueContents.payload(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))records.
   have Current:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Evaluate.
   have Origin:=@IMCExceptionOrdinarySelectedArithmeticWB.IMCExceptionOrdinarySelectedArithmeticWB.actual_origin choices inputs initial after next_records Current.
   have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after)Origin.
   have[_[_ ValidSlot]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)Tokens(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
   rewrite Slot /EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in ValidSlot.
   have Valid:is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false.
   { case Idle:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))))in ValidSlot|-*;first discriminate ValidSlot. reflexivity. }
   have RefReset:is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true.
   { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)). exact Reset. }
   have [_ Allowed]:=FrontendIMCStrictJointRun.FrontendIMCStrictJointRun.valid_imc_at_point
      choices _ initial _ Initialize (proj1 (proj1 Domain)) after next_records Current.
   have Partition:=IMCLegalReferenceActualSelection.IMCLegalReferenceActualSelection.actual_selected
      (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)
      (Allowed Valid) Valid ((proj2 (proj2 (proj1 Domain))) RefReset Valid).
   destruct Partition as[Ordinary|[f[Member Active]]].
   + have Result:=IMCExceptionRFActualOrdinaryAllLoadsLinkStep.IMCExceptionRFActualOrdinaryAllLoadsLinkStep.actual_step choices inputs initial before after records events owner Initialize Along Domain Past Link Evaluate Ledger(proj1 Joint)Slot Reset Ordinary DivBoundary.
     destruct Result as[Related|[row[n[Entry Active]]]];first exact Related.
     have Bound:=IMDispatchWellformed.IMDispatchWellformed.entry row(IMActualInstructionDispatch.IMActualInstructionDispatch.DPC n)Entry.
     destruct n as[|[|[|n]]];last discriminate Bound.
     * exact(IMCExceptionOrdinaryWeakPCWritebackStep.IMCExceptionOrdinaryWeakPCWritebackStep.actual_step IMPCArithmeticCapture.IMPCArithmeticCapture.OpAUIPC choices inputs initial before after records events owner Initialize (proj1 Domain) Past Link Evaluate Ledger Joint Slot Active(proj1 Canonical IMPCArithmeticCapture.IMPCArithmeticCapture.OpAUIPC Active)Reset).
     * exact(IMCExceptionOrdinaryWeakPCWritebackStep.IMCExceptionOrdinaryWeakPCWritebackStep.actual_step IMPCArithmeticCapture.IMPCArithmeticCapture.OpJAL choices inputs initial before after records events owner Initialize (proj1 Domain) Past Link Evaluate Ledger Joint Slot Active(proj1 Canonical IMPCArithmeticCapture.IMPCArithmeticCapture.OpJAL Active)Reset).
     * exact(IMCExceptionOrdinaryWeakPCWritebackStep.IMCExceptionOrdinaryWeakPCWritebackStep.actual_step IMPCArithmeticCapture.IMPCArithmeticCapture.OpJALR choices inputs initial before after records events owner Initialize (proj1 Domain) Past Link Evaluate Ledger Joint Slot Active(proj1 Canonical IMPCArithmeticCapture.IMPCArithmeticCapture.OpJALR Active)Reset).
   + apply(IMCExceptionRFActualCompressedRFStep.IMCExceptionRFActualCompressedRFStep.actual_step f choices inputs initial before after records events owner Initialize Along Domain Past Link Evaluate Ledger Joint Slot Member Active);last exact Reset.
     move=>Same. subst f. apply(proj2 Canonical). exact Active.

 - exact(IMActualKnownRFProgress.IMActualKnownRFProgress.idle_actual_step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after events Link Evaluate Ledger(proj1 Joint)Slot Reset).
Qed.
End IMCExceptionRFWeakJointRFComponent.
