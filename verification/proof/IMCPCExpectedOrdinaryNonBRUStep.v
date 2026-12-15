From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCReceiptCheckerFields IMCReferenceOrdinaryNonBRUNext ReferenceSLLWGuardExclusion ReferenceMemoryInstructionView BranchPCRFJointResolvedStep IMWeakPCFrontier IMStrictLinkedCheckerWindow ActualReferenceReset.
Module IMCPCExpectedOrdinaryNonBRUStep.
















Lemma bru_shapes:all(fun row=>(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id row==NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)&&
 (low 7(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)==ones 7)&&NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row))NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma bru_members:List.Forall(fun row=>List.In row NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_rows.
Proof. unfold NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_rows;repeat(apply List.Forall_cons;[cbn[NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows List.In];tauto|]);constructor. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_rows NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_ids.
Theorem active_bru_opcode {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 IMCReferenceOrdinaryNonBRUNext.IMCReferenceOrdinaryNonBRUNext.bru_active(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>[id[Member Active]].
 change(List.In id(map NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_rows))in Member.
 apply List.in_map_iff in Member as[row[ID Member]]. subst id.
 have RM:=proj1(List.Forall_forall _ _)bru_members row Member.
 have /andP[/andP[/eqP Identity /eqP Mask] Literal]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bru_shapes Member.
 have Pattern:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern row view RM ltac:(rewrite Identity;exact Active).
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 7(low 32(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)Mask Pattern.
 rewrite(low_low _(erefl true:7<=32))in Low.
 have Decoded:NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { unfold NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode in Literal|-*. by rewrite Low. }
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
 - rewrite Shape in Decoded. vm_compute in Decoded. discriminate Decoded.
 - case Blocked:(is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
   + rewrite Shape in Decoded. vm_compute in Decoded. discriminate Decoded.
   + rewrite Shape /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode !(low_low _(erefl true:7<=32))in Decoded. exact Decoded.
Qed.
Definition classifier code:=NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code && ~~NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru code.
Lemma nonbru_successor pc saved code:classifier code ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=low 39(LoFirrtl.addB_ext(low 39 pc)(from_nat 3 4)).
Proof.
 move=>/andP[Encoding NonBRU]. unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.normalized_successor. rewrite Encoding.
 move:NonBRU. unfold NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.normalized_successor,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru.
 destruct(NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch code),(NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal code),(NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr code);move=>NonBRU;try discriminate NonBRU;reflexivity.
Qed.
(* expected/reference_match and owner-PC matching below are exactly the
   internal ghost induction goals already declared in Ledger. No new scope. *)
Theorem actual_obligation choices inputs initial before after records expected last:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation choices before after expected last classifier.
Proof.
 move=>Init Domain Past Link Eval.
 unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation.
 move=>Previous Reset owner receipt Retire Receipt NonBRU OwnerPC.
 have/andP[Encoding NotBRU]:=NonBRU.
 have[Valid Raw]:=NutProof.IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.actual_fields choices inputs initial before after records owner receipt Past Link Eval Retire Receipt.
 have Future:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have RawEncoding:low 2(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=ones 2.
 { rewrite Raw(low_low _ (erefl true:2<=32)). exact(elimT eqP Encoding). }
 have Next:=IMCReferenceOrdinaryNonBRUNext.IMCReferenceOrdinaryNonBRUNext.actual_next_partition choices _ initial _ after _ Init Domain Future Valid RawEncoding.
 have ReferenceNonBRU:NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false.
 { move/negbTE:NotBRU=>NZ.
   rewrite Raw /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode !(low_low _(erefl true:7<=32)). exact NZ. }
 destruct Next as[Next|BRU];last first.
 { have Incompatible:=active_bru_opcode(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)BRU.
   rewrite ReferenceNonBRU in Incompatible. discriminate Incompatible. }
 have Advance:NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after expected last=(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt,Some receipt).
 { by rewrite/NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance Reset Retire Receipt. }
 have ResetRef:is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true.
 { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)). exact Reset. }
 have[rv[Store State]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Carry:=IMWeakPCFrontier.IMWeakPCFrontier.reference_carry choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)rv.
 have Cursor:low 39 expected=low 39(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))).
 { rewrite -Store Carry(low_low _(erefl true:39<=64)). exact Previous. }
 have Aligned:low 39(low 39(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_pc receipt))=low 39(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))).
 { by rewrite(low_low _(leqnn 39))OwnerPC Cursor. }
 unfold IMCReferenceOrdinaryNonBRUNext.IMCReferenceOrdinaryNonBRUNext.sequential_next in Next. rewrite ResetRef in Next.
 unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match. rewrite Advance /= (NutProof.IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(nonbru_successor _ _ _ NonBRU)(low_low _(leqnn 39))Next(low_low _(erefl true:39<=64)).
 exact(BranchPCRFJointResolvedStep.BranchPCRFJointResolvedStep.add_low39 _ _ _ Aligned).
Qed.
End IMCPCExpectedOrdinaryNonBRUStep.
