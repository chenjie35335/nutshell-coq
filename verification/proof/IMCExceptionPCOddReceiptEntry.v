From NutProof Require IMCExceptionBRUCurrentReceiptNoRedirect IMCExceptionOrdinaryLink IMCExceptionPCSuccessorRetirement.
From NutProof Require FrontendIMCLegalInstructionDomain.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualRegisterLane EXMemoryReportExecutionAncestor FrontendDecoderOwnerLedger FrontendIMCLegalInstructionDomain IMCCapturePCEven IMCFetchActivePendingHistory IMCPCActualCausalRoutes IMCPCActualSuccessorLedger IMCPCConcreteCausalLedger IMCPCExpectedCursorLedger IMCPCJointInvariantDraft IMCPCJointSchema IMCPCReceiptCausalProvenance IMCPCReceiptLedgerLift LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge.

Module IMCExceptionPCOddReceiptEntry.
Lemma actual_entry choices inputs initial before after records entry last origins items sources owners owner receipt parent:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 owners owner=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent,IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 lsb(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)=true ->
 IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.receipt_entry choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)parent(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt) /\
 lsb(low 39(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))=true.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd.
 have Bru:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru Jalr orbT.
 have Saved:=IMCExceptionBRUCurrentReceiptNoRedirect.IMCExceptionBRUCurrentReceiptNoRedirect.current_receipt_prediction choices inputs initial before after records entry last origins items sources owners owner receipt(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered[::])Init Domain Run Flow Source Link EvalAfter Retire Receipt NoRedirect Bru.
 change(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt=low 39(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))in Saved.
 split.
 - exact(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.actual_jalr choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)parent(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)before after records entry last origins items sources owners owner receipt Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Saved Odd Logic.eq_refl).
 - by rewrite -Saved.
Qed.
(* The actual receipt determines the normalized entry. The physical route
   remains intact, including its original raw input and complete cause list. *)
Lemma normalized_path choices initial whole parent first expected cursor debts:
 IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.receipt_entry choices initial whole parent expected ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.selected_route choices initial whole parent first(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))cursor debts ->
 exists raw actual causes,
 IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route choices initial whole parent first raw actual causes /\
 IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.route choices initial whole parent first expected actual causes /\
 low 39 raw=low 39(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)) /\
 low 39 cursor=low 39 actual /\(forall cause,List.In cause causes ->List.In cause debts).
Proof.
 move=>Entry[raw[actual[causes[Route[Input[Output Inherited]]]]]].
 exists raw,actual,causes. split;first exact Route. split.
 - exact(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.normalized_receipt choices initial whole parent first expected raw actual causes Entry(Logic.eq_sym Input)Route).
 - exact(conj(Logic.eq_sym Input)(conj Output Inherited)).
Qed.
Lemma odd_route_end choices initial whole parent first raw actual causes:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route choices initial whole parent first raw actual causes ->
 low 39 raw=low 39(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)) ->
 lsb(low 39(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))=true ->
 (forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause) ->lsb(low 39 actual)=true.
Proof.
 move=>Domain Route Input Odd Compatible.
 have Same:=IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route_sound _ _ _ _ _ _ _ _ Domain Route Compatible.
 by rewrite -Same Input.
Qed.
Lemma adjacent_explanations choices initial whole parentcell child expected:
 (forall parent,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id parentcell= EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store parentcell=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent ->
 IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.receipt_entry choices initial whole parent expected /\lsb(low 39(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))=true) ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.adjacent choices initial whole parentcell child ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 exists causes,(forall cause,List.In cause causes ->List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes child)) /\
 (forall cause,List.In cause causes ->IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.cell_fact choices initial whole expected child cause) /\
 ((forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause) ->lsb(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child)=true).
Proof.
 move=>Entry[parent[first[captured[records[cursor[Id[Store[[plan][Span[Run[Capture[ChildId[ChildStore PC]]]]]]]]]]]]]Domain.
 have[Receipt Odd]:=Entry parent Id Store.
 have[raw[actual[causes[Route[Normalized[Input[Output Inherited]]]]]]]:=normalized_path _ _ _ _ _ _ _ _ Receipt(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.prediction_path _ _ _ _ _ _ _ plan).
 exists causes. split;first exact Inherited. split.
 - move=>cause Member. exists parent,first,captured,records,expected,actual,causes.
   exact(conj Normalized(conj Span(conj Run(conj Capture(conj ChildId(conj ChildStore(conj Member(conj Logic.eq_refl(Logic.eq_trans PC Output))))))))).
 - move=>Compatible. rewrite PC Output. exact(odd_route_end _ _ _ _ _ _ _ _ Domain Route Input Odd Compatible).
Qed.
Lemma pending_explanations choices initial whole current parentcell expected cursor debts:
 (forall parent,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id parentcell= EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store parentcell=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent ->
 IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.receipt_entry choices initial whole parent expected /\lsb(low 39(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))=true) ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.pending choices initial whole current parentcell cursor debts ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 exists causes,(forall cause,List.In cause causes ->List.In cause debts) /\
 (forall cause,List.In cause causes ->IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.pending choices initial whole current expected cursor cause) /\
 ((forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause) ->lsb(low 39 cursor)=true).
Proof.
 move=>Entry[parent[first[Id[Store[[plan]Span]]]]]Domain.
 have[Receipt Odd]:=Entry parent Id Store.
 have[raw[actual[causes[Route[Normalized[Input[Output Inherited]]]]]]]:=normalized_path _ _ _ _ _ _ _ _ Receipt(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.prediction_path _ _ _ _ _ _ _ plan).
 exists causes. split;first exact Inherited. split.
 - move=>cause Member. exists parent,first,expected,actual,causes.
   exact(conj Normalized(conj Span(conj Member(conj Logic.eq_refl Output)))).
 - move=>Compatible. rewrite Output. exact(odd_route_end _ _ _ _ _ _ _ _ Domain Route Input Odd Compatible).
Qed.
Theorem actual_adjacent_explanations choices inputs initial before after records entry last origins items sources owners owner receipt parentcell child:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id parentcell,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store parentcell) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 lsb(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)=true ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.adjacent choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)parentcell child ->
 exists causes,(forall cause,List.In cause causes ->List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes child)) /\
 (forall cause,List.In cause causes ->IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.cell_fact choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)child cause) /\
 ((forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause) ->lsb(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child)=true).
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Adjacent.
 apply(adjacent_explanations choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)parentcell child(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt));[|exact Adjacent|exact(proj1 Domain)].
 move=>parent Id Store. apply(actual_entry choices inputs initial before after records entry last origins items sources owners owner receipt parent Init Domain Run Flow Link EvalAfter);try assumption.
 by rewrite -Id -Store.
Qed.
Theorem actual_pending_explanations choices inputs initial before after records entry last origins items sources owners owner receipt parentcell cursor debts:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id parentcell,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store parentcell) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 lsb(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)=true ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.pending choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before parentcell cursor debts ->
 exists causes,(forall cause,List.In cause causes ->List.In cause debts) /\
 (forall cause,List.In cause causes ->IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.pending choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)cursor cause) /\
 ((forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause) ->lsb(low 39 cursor)=true).
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Pending.
 apply(pending_explanations choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before parentcell(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)cursor debts);[|exact Pending|exact(proj1 Domain)].
 move=>parent Id Store. apply(actual_entry choices inputs initial before after records entry last origins items sources owners owner receipt parent Init Domain Run Flow Link EvalAfter);try assumption.
 by rewrite -Id -Store.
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
Lemma pending_await_chain choices reset_sample initial whole current expected cursor debts cache relay q seed pending0 anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay q seed pending0 ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices current q pending0(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor) ->low 39 cursor=low 39 anchor ->
 (exists causes,(forall cause,List.In cause causes ->List.In cause debts) /\
 (forall cause,List.In cause causes ->IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.pending choices initial whole current expected cursor cause) /\
 ((forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause) ->lsb(low 39 cursor)=true)) ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole current)expected[::]cursor debts.
Proof.
 move=>Init Domain History Realized Cursor[causes[Inherited[Explains Odd]]].
 have[All|[cause[Member Bad]]]:=causes_good_or_bad causes.
 - right;right. have OddCursor:=Odd All.
   have OddAnchor:lsb anchor=true by rewrite Cursor(@lsb_low anchor 39 (erefl true:0<39))in OddCursor.
   exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.actual_odd choices initial whole current expected cursor reset_sample cache relay q seed pending0 anchor Init Domain History Realized OddAnchor Cursor).
 - right;left. exists cause. exact(conj(Inherited cause Member)(conj Bad(Explains cause Member))).
Qed.
Theorem actual_pending_await_input choices inputs initial before after records entry last origins items sources owners owner receipt parentcell cursor debts cache relay q seed pending0 anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id parentcell,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store parentcell) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 lsb(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)=true ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.pending choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before parentcell cursor debts ->
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before cache relay q seed pending0 ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices before q pending0(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor) ->low 39 cursor=low 39 anchor ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)[::]cursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Pending History Realized Cursor.
 have Explained:=actual_pending_explanations choices inputs initial before after records entry last origins items sources owners owner receipt parentcell cursor debts Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Pending.
 exact(pending_await_chain choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)cursor debts cache relay q seed pending0 anchor Init(proj1 Domain)History Realized Cursor Explained).
Qed.
Lemma adjacent_child_even choices initial whole parentcell child:
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.adjacent choices initial whole parentcell child ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->lsb(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child)=false.
Proof.
 move=>[parent[first[captured[records[cursor[Id[Store[Plan[Span[Run[Capture[ChildId[ChildStore PC]]]]]]]]]]]]]Domain.
 rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc ChildStore.
 exact(IMCCapturePCEven.IMCCapturePCEven.actual_capture_low_even choices initial whole captured records Run Capture).
Qed.
Theorem actual_adjacent_entry choices inputs initial before after records entry last origins items sources owners owner receipt parentcell child:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id parentcell,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store parentcell) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 lsb(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)=true ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.adjacent choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)parentcell child ->
 exists cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes child) /\~IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause /\
 IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.cell_fact choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)child cause.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Adjacent.
 have[causes[Inherited[Explains OddEnd]]]:=actual_adjacent_explanations choices inputs initial before after records entry last origins items sources owners owner receipt parentcell child Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Adjacent.
 have Even:=adjacent_child_even _ _ _ _ _ Adjacent(proj1 Domain).
 have[All|[cause[Member Bad]]]:=causes_good_or_bad causes.
 - have Impossible:=OddEnd All. rewrite Even in Impossible. discriminate Impossible.
 - exists cause. exact(conj(Inherited cause Member)(conj Bad(Explains cause Member))).
Qed.
Theorem actual_adjacent_chain choices inputs initial before after records entry last origins items sources owners owner receipt parentcell child rest cursor debts:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id parentcell,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store parentcell) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 lsb(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)=true ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.adjacent choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)parentcell child ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction child)rest cursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)(child::rest)cursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Adjacent Tail.
 split;last exact(IMCPCReceiptLedgerLift.IMCPCReceiptLedgerLift.chain_lift _ _ _ _ _ _ _ _ Tail). right.
 exact(actual_adjacent_entry choices inputs initial before after records entry last origins items sources owners owner receipt parentcell child Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect Odd Adjacent).
Qed.
Theorem actual_nonempty_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired child tail oldcursor debts owner receipt:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample NutCoreModel.lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last_entry origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id retired,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store retired) ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc retired ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)expected(retired::child::tail)oldcursor debts ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before(retired::child::tail)oldcursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)(child::tail)oldcursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 have Result:=IMCExceptionPCSuccessorRetirement.IMCExceptionPCSuccessorRetirement.actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired(child::tail)oldcursor debts owner receipt Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 destruct Result as[New|[Jalr[Odd[Saved[ActualLedger Unequal]]]]].
 - exact(IMCPCReceiptLedgerLift.IMCPCReceiptLedgerLift.chain_lift _ _ _ _ _ _ _ _ New).
 - have RawOdd:lsb(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)=true by rewrite Saved.
   exact(actual_adjacent_chain choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired child tail oldcursor debts Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect RawOdd(proj1 ActualLedger)(proj2(proj2 Chain))).
Qed.
Theorem actual_empty_remove_await_input choices inputs initial before after records entry last_entry origins items sources owners expected retired oldcursor debts owner receipt cache relay q seed pending0 anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample NutCoreModel.lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last_entry origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id retired,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store retired) ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc retired ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)expected[::retired]oldcursor debts ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before[::retired]oldcursor debts ->
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before cache relay q seed pending0 ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices before q pending0(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor) ->low 39 oldcursor=low 39 anchor ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)[::]oldcursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger History Realized Cursor.
 have Result:=IMCExceptionPCSuccessorRetirement.IMCExceptionPCSuccessorRetirement.actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired[::]oldcursor debts owner receipt Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 destruct Result as[New|[Jalr[Odd[Saved[ActualLedger Unequal]]]]].
 - exact(IMCPCReceiptLedgerLift.IMCPCReceiptLedgerLift.chain_lift _ _ _ _ _ _ _ _ New).
 - have RawOdd:lsb(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)=true by rewrite Saved.
   exact(actual_pending_await_input choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired oldcursor debts cache relay q seed pending0 anchor Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect RawOdd ActualLedger History Realized Cursor).
Qed.
End IMCExceptionPCOddReceiptEntry.
