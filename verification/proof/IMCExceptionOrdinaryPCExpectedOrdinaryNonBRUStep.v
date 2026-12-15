From NutProof Require FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionOrdinaryLink IMCExceptionOrdinaryReferenceOrdinaryNonBRUNext.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCReceiptCheckerFields ReferenceSLLWGuardExclusion ReferenceMemoryInstructionView BranchPCRFJointResolvedStep IMWeakPCFrontier IMStrictLinkedCheckerWindow ActualReferenceReset.
Module IMCExceptionOrdinaryPCExpectedOrdinaryNonBRUStep.

Lemma bru_shapes:all(fun row=>(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id row==ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)&&
 (low 7(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)==ones 7)&&IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row))ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma bru_members:List.Forall(fun row=>List.In row ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_rows.
Proof. unfold ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_rows;repeat(apply List.Forall_cons;[cbn[ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows List.In];tauto|]);constructor. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_rows ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_ids.
Theorem active_bru_opcode {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 IMCExceptionOrdinaryReferenceOrdinaryNonBRUNext.IMCExceptionOrdinaryReferenceOrdinaryNonBRUNext.bru_active(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>[id[Member Active]].
 change(List.In id(map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_rows))in Member.
 apply List.in_map_iff in Member as[row[ID Member]]. subst id.
 have RM:=proj1(List.Forall_forall _ _)bru_members row Member.
 have /andP[/andP[/eqP Identity /eqP Mask] Literal]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bru_shapes Member.
 have Pattern:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern row view RM ltac:(rewrite Identity;exact Active).
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 7(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)Mask Pattern.
 rewrite(low_low _(erefl true:7<=32))in Low.
 have Decoded:IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { unfold IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode in Literal|-*. by rewrite Low. }
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
 - rewrite Shape in Decoded. vm_compute in Decoded. discriminate Decoded.
 - case Blocked:(is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
   + rewrite Shape in Decoded. vm_compute in Decoded. discriminate Decoded.
   + rewrite Shape /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode !(low_low _(erefl true:7<=32))in Decoded. exact Decoded.
Qed.
Definition classifier code:=IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code && ~~IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru code.
Lemma nonbru_successor pc saved code:classifier code ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=low 39(LoFirrtl.addB_ext(low 39 pc)(from_nat 3 4)).
Proof.
 move=>/andP[Encoding NonBRU]. unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor,IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.normalized_successor. rewrite Encoding.
 move:NonBRU. unfold IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.normalized_successor,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru.
 destruct(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch code),(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal code),(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr code);move=>NonBRU;try discriminate NonBRU;reflexivity.
Qed.
(* expected/reference_match and owner-PC matching below are exactly the
   internal ghost induction goals already declared in Ledger. No new scope. *)
Theorem actual_obligation choices inputs initial before after records expected last:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation choices before after expected last classifier.
Proof.
 move=>Init Domain Past Link Eval.
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation.
 move=>Previous Reset owner receipt Retire Receipt NonBRU OwnerPC.
 have/andP[Encoding NotBRU]:=NonBRU.
 have[Valid Raw]:=IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.actual_fields choices inputs initial before after records owner receipt Past Link Eval Retire Receipt.
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have RawEncoding:low 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=ones 2.
 { rewrite Raw(low_low _ (erefl true:2<=32)). exact(elimT eqP Encoding). }
 have Next:=IMCExceptionOrdinaryReferenceOrdinaryNonBRUNext.IMCExceptionOrdinaryReferenceOrdinaryNonBRUNext.actual_next_partition choices _ initial _ after _ Init (conj (proj1 Domain) (proj2 (proj2 Domain))) Future Valid RawEncoding.
 have ReferenceNonBRU:IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false.
 { move/negbTE:NotBRU=>NZ.
   rewrite Raw /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode !(low_low _(erefl true:7<=32)). exact NZ. }
 destruct Next as[Next|BRU];last first.
 { have Incompatible:=active_bru_opcode(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)BRU.
   rewrite ReferenceNonBRU in Incompatible. discriminate Incompatible. }
 have Advance:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after expected last=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt,Some receipt).
 { by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance Reset Retire Receipt. }
 have ResetRef:is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true.
 { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)). exact Reset. }
 have[rv[Store State]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Carry:=IMWeakPCFrontier.IMWeakPCFrontier.reference_carry choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)rv.
 have Cursor:low 39 expected=low 39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))).
 { rewrite -Store Carry(low_low _(erefl true:39<=64)). exact Previous. }
 have Aligned:low 39(low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_pc receipt))=low 39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))).
 { by rewrite(low_low _(leqnn 39))OwnerPC Cursor. }
 unfold IMCExceptionOrdinaryReferenceOrdinaryNonBRUNext.IMCExceptionOrdinaryReferenceOrdinaryNonBRUNext.sequential_next in Next. rewrite ResetRef in Next.
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match. rewrite Advance /= (IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(nonbru_successor _ _ _ NonBRU)(low_low _(leqnn 39))Next(low_low _(erefl true:39<=64)).
 exact(BranchPCRFJointResolvedStep.BranchPCRFJointResolvedStep.add_low39 _ _ _ Aligned).
Qed.
End IMCExceptionOrdinaryPCExpectedOrdinaryNonBRUStep.
