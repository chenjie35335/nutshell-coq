From NutProof Require IMCExceptionBRUCurrentReceiptNoRedirect IMCExceptionOrdinaryLink.
From NutProof Require FrontendIMCLegalInstructionDomain.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualRegisterLane EXMemoryReportExecutionAncestor FrontendDecoderOwnerLedger FrontendIMCLegalInstructionDomain IBFWaitingFirstConsumer IMCCaptureControlFacts IMCPCActualCausalRoutes IMCPCActualRetirementSuccessor IMCPCActualSuccessorLedger IMCPCConcreteCausalLedger IMCPCExpectedCursorLedger IMCPCJointInvariantDraft IMCPCJointSchema IMCPCReceiptCaptureSuccessor IMCPCReceiptCheckerFields IMCPCSuccessorShapes LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge.

Module IMCExceptionPCSuccessorRetirement.

Lemma pending_cursor choices initial whole current expected old new cause:
 low 39 old=low 39 new ->IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole current expected old cause ->IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole current expected new cause.
Proof.
 move=>Same[parent[first[e[a[causes[Route[Span[Member[Expected Cursor]]]]]]]]].
 exists parent,first,e,a,causes. exact(conj Route(conj Span(conj Member(conj Expected(Logic.eq_trans(Logic.eq_sym Same)Cursor))))).
Qed.
Lemma quiet_chain choices initial whole before after expected cells oldcursor newcursor debts:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole before after ->low 39 oldcursor=low 39 newcursor ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole before)expected cells oldcursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole after)expected cells newcursor debts.
Proof.
 move=>Quiet Cursor. elim:cells expected=>[|c rest IH]expected /=.
 - move=>[Equal|[[cause[Member[Bad Explains]]]|Blocked]].
   + left. by rewrite -Cursor.
   + right;left. exists cause. split;first exact Member. split;first exact Bad.
     apply(pending_cursor choices initial whole after expected oldcursor newcursor cause Cursor).
     exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending_transport choices initial whole before after expected oldcursor cause Explains(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.waiting_safe choices initial whole before after Quiet)).
   + right;right.
     have Transport:=IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.blocked_transport choices initial whole before after expected oldcursor Blocked Quiet.
     destruct Transport as[reset_sample cache relay q seed pending0 anchor Init Domain Trace Realized Odd PC].
     eapply IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.actual_odd;try eassumption. by rewrite -Cursor.

 - move=>[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Lemma selected_rebase choices initial whole parent first old new cursor debts:
 low 39 new=low 39 old ->IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.selected_route choices initial whole parent first old cursor debts ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.selected_route choices initial whole parent first new cursor debts.
Proof.
 move=>Same[e[a[causes[Route[Expected[Cursor Inherited]]]]]].
 exists e,a,causes. exact(conj Route(conj(Logic.eq_trans Same Expected)(conj Cursor Inherited))).
Qed.
Theorem receipt_exit_path choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired parent first cursor debts
 (plan:IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.exit_plan choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)parent first cursor debts):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample NutCoreModel.lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last_entry origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id retired,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store retired) ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc retired ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store retired=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.selected_route choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)parent first(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)cursor debts \/
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true /\lsb(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired)=true /\
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired /\
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.selected_route choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)parent first(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired)cursor debts).
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC Store NoRedirect.
 case Bru:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
 - have Saved:=IMCExceptionBRUCurrentReceiptNoRedirect.IMCExceptionBRUCurrentReceiptNoRedirect.current_receipt_prediction choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired Init Domain Run Flow Source Link EvalAfter Retire Receipt NoRedirect Bru.
   have Prediction:IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.selected_route choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)parent first(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired)cursor debts.
   { apply(selected_rebase _ _ _ _ _ (Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))).
     - by rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction Store(low_low _(leqnn 39)).
     - exact(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.prediction_path _ _ _ _ _ _ _ plan). }
   have Formula:=IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt.
   case JALR:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
   + case Odd:(lsb(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired)).
     * right. exact(conj Logic.eq_refl(conj Logic.eq_refl(conj Saved Prediction))).
     * left. apply(selected_rebase _ _ _ _ _ (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired));last exact Prediction.
       rewrite Formula(IMCPCSuccessorShapes.IMCPCSuccessorShapes.jalr_successor _ _ _ JALR)Saved.
       have Width:low 39(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired)=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired by rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction(low_low _(leqnn 39)).
       have Even:lsb(low 39(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired))=false by rewrite Width.
       by rewrite /IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.clear_target_bit0(IMCPCActualRetirementSuccessor.IMCPCActualRetirementSuccessor.clear_even _ Even)Width.
   + left. apply(selected_rebase _ _ _ _ _ (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired));last exact Prediction.
     case Branch:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
     * by rewrite Formula(IMCPCSuccessorShapes.IMCPCSuccessorShapes.branch_successor _ _ _ Branch)Saved(low_low _(leqnn 39)).
     * have Jal:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true.
       { by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru Branch JALR orbF in Bru. }
       by rewrite Formula(IMCPCSuccessorShapes.IMCPCSuccessorShapes.jal_successor _ _ _ Jal)Saved(low_low _(leqnn 39)).
 - have[NonBRU Next]:=IMCPCReceiptCaptureSuccessor.IMCPCReceiptCaptureSuccessor.receipt_capture_nonbru _ _ _ _ _ _ _ _ _ _ owner receipt retired Flow Receipt Source PC Bru.
   left. apply(selected_rebase _ _ _ _ _ (IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))).
   + by rewrite Next Store/IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(low_low _(leqnn 39)).
   + apply(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.sequential_path _ _ _ _ _ _ _ plan). by rewrite -Store.
Qed.
Lemma raw_decidable cause:{IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause}+{~IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause}.
Proof. destruct cause;cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility];apply List.list_eq_dec;decide equality. Qed.
Lemma causes_good_or_bad causes:
 (forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause) \/
 exists cause,List.In cause causes /\~IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause.
Proof.
 elim:causes=>[|cause rest IH].
 - left. by move=>other.
 - case:(raw_decidable cause)=>[Good|Bad].
   + destruct IH as[All|[other[Member Bad]]].
     * left. move=>other[Same|Member];first by subst other. exact(All other Member).
     * right. exists other. split;last exact Bad. by right.
   + right. exists cause. split;last exact Bad. by left.
Qed.
Lemma selected_child choices initial whole current expected child rest cursor debts parent first captured records routecursor:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.selected_route choices initial whole parent first expected routecursor(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes child) ->
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first captured ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole captured records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices captured) ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id child= EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices captured ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store child=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices captured ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child=low 39 routecursor ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole current)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction child)rest cursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole current)expected(child::rest)cursor debts.
Proof.
 move=>Domain[e[a[causes[Route[Expected[Cursor Inherited]]]]]]Span Run Capture Id Store PC Tail.
 split;last exact Tail. case Equal:(low 39 e==low 39 a).
 - move/eqP:Equal=>Equal. left. by rewrite PC Cursor Expected Equal.
 - have[All|[cause[Member Bad]]]:=causes_good_or_bad causes.
   + have Same:=IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route_sound _ _ _ _ _ _ _ _ Domain Route All. rewrite Same eq_refl in Equal. discriminate Equal.
   + right. exists cause. split;first exact(Inherited cause Member). split;first exact Bad.
     exists parent,first,captured,records,e,a,causes.
     exact(conj Route(conj Span(conj Run(conj Capture(conj Id(conj Store(conj Member(conj Expected(Logic.eq_trans PC Cursor))))))))).
Qed.
Lemma selected_pending choices initial whole current expected cursor debts parent first:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.selected_route choices initial whole parent first expected cursor debts ->
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first current ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole current)expected[::]cursor debts.
Proof.
 move=>Domain[e[a[causes[Route[Expected[Cursor Inherited]]]]]]Span.
 cbn[IMCPCJointSchema.IMCPCJointSchema.cells_from]. case Equal:(low 39 e==low 39 a).
 - move/eqP:Equal=>Equal. left. by rewrite Expected Cursor Equal.
 - have[All|[cause[Member Bad]]]:=causes_good_or_bad causes.
   + have Same:=IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route_sound _ _ _ _ _ _ _ _ Domain Route All. rewrite Same eq_refl in Equal. discriminate Equal.
   + right;left. exists cause. split;first exact(Inherited cause Member). split;first exact Bad.
     exists parent,first,e,a,causes. exact(conj Route(conj Span(conj Member(conj Expected Cursor)))).
Qed.
Definition boundary(rest:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)(cursor:bits):bits:=
 match rest with[::]=>low 39 cursor|child::_=>IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child end.
(* The odd alternative retains the complete actual successor ledger. It does
   not manufacture a blocked epoch: Wait3 can change the physical cursor. *)
Theorem actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired rest oldcursor debts owner receipt:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample NutCoreModel.lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last_entry origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id retired,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store retired) ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc retired ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)expected(retired::rest)oldcursor debts ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before(retired::rest)oldcursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)rest oldcursor debts \/
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true /\lsb(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired)=true /\IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired /\
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before(retired::rest)oldcursor debts /\
 low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)<>boundary rest oldcursor).
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 have Finish:IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)rest oldcursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)rest oldcursor debts by [].
 case Rest:rest=>[|child tail]in Chain Ledger Finish|-*.
 - destruct Ledger as[parent[first[Id[Store[[plan]Span]]]]].
   have Paths:=receipt_exit_path choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired parent first oldcursor debts plan Init Domain Run Flow Link EvalAfter Retire Receipt Source PC Store NoRedirect.
   destruct Paths as[Path|[Jalr[Odd[Saved Path]]]].
   + left. apply Finish. exact(selected_pending _ _ _ _ _ _ _ _ _ (proj1 Domain)Path Span).
   + case Equal:(low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)==low 39 oldcursor).
     * left. apply Finish. left. exact(eqP Equal).
     * right. repeat split;try assumption.
       -- exists parent,first. exact(conj Id(conj Store(conj(inhabits plan)Span))).
       -- move=>Same. rewrite Same eq_refl in Equal. discriminate Equal.
 - destruct Ledger as[Adjacent SuffixLedger].
   destruct Adjacent as[parent[first[captured[captured_records[routecursor[Id[Store[[plan][Span[CapturedRun[Capture[ChildId[ChildStore ChildPC]]]]]]]]]]]]].
   have Paths:=receipt_exit_path choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired parent first routecursor(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes child)plan Init Domain Run Flow Link EvalAfter Retire Receipt Source PC Store NoRedirect.
   have Tail:=proj2(proj2 Chain).
   destruct Paths as[Path|[Jalr[Odd[Saved Path]]]].
   + left. apply Finish. exact(selected_child _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Domain)Path Span CapturedRun Capture ChildId ChildStore ChildPC Tail).
   + case Equal:(low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)==IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child).
     * left. apply Finish. split;last exact Tail. left. exact(Logic.eq_sym(eqP Equal)).
     * right. split;first exact Jalr. split;first exact Odd. split;first exact Saved. split.
       -- split;last exact SuffixLedger. exists parent,first,captured,captured_records,routecursor.
          exact(conj Id(conj Store(conj(inhabits plan)(conj Span(conj CapturedRun(conj Capture(conj ChildId(conj ChildStore ChildPC)))))))).
       -- move=>Same. rewrite Same eq_refl in Equal. discriminate Equal.
Qed.
Theorem actual_remove choices inputs initial before after records entry last_entry origins items sources owners expected last retired rest oldcursor newcursor debts owner receipt:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample NutCoreModel.lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last_entry origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id retired,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store retired) ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc retired ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->low 39 oldcursor=low 39 newcursor ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)expected(retired::rest)oldcursor debts ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before(retired::rest)oldcursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after expected last).1 rest newcursor debts \/
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true /\lsb(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired)=true /\IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction retired /\
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before(retired::rest)oldcursor debts /\
 low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)<>boundary rest oldcursor).
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Clear Quiet Cursor Chain Ledger.
 have Result:=actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired rest oldcursor debts owner receipt Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 destruct Result as[New|Odd];last by right.
 left. rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance Clear Retire Receipt /=. exact(quiet_chain _ _ _ _ _ _ _ _ _ _ Quiet Cursor New).
Qed.
End IMCExceptionPCSuccessorRetirement.
