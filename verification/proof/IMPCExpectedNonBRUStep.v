From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCReceiptCheckerFields IMReferenceNonBRUNext ReferenceSLLWGuardExclusion ReferenceMemoryInstructionView BranchPCRFJointResolvedStep IMWeakPCFrontier IMStrictLinkedCheckerWindow ActualReferenceReset.
Module IMPCExpectedNonBRUStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module Fields:=IMPCReceiptCheckerFields.IMPCReceiptCheckerFields.
Module SeqPC:=ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Lemma bru_shapes:all(fun row=>(B.guard_id row==B.class_id row)&&
 (low 7(G.mask32 row)==ones 7)&&E.is_bru(G.literal32 row))SeqPC.bru_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma bru_members:List.Forall(fun row=>List.In row B.all_rows)SeqPC.bru_rows.
Proof. unfold SeqPC.bru_rows;repeat(apply List.Forall_cons;[cbn[B.all_rows List.In];tauto|]);constructor. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp B.all_rows SeqPC.bru_rows SeqPC.bru_ids.
Theorem active_bru_opcode {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 IMReferenceNonBRUNext.IMReferenceNonBRUNext.bru_active(A.lane_store view) ->
 E.is_bru(Store.acc 9773%num(A.lane_store view))=true.
Proof.
 move=>[id[Member Active]].
 change(List.In id(map B.class_id SeqPC.bru_rows))in Member.
 apply List.in_map_iff in Member as[row[ID Member]]. subst id.
 have RM:=proj1(List.Forall_forall _ _)bru_members row Member.
 have /andP[/andP[/eqP Identity /eqP Mask] Literal]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bru_shapes Member.
 have Pattern:=G.selected_pattern row view RM ltac:(rewrite Identity;exact Active).
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 7(low 32(Store.acc 14936%num(A.lane_store view)))(G.mask32 row)(G.literal32 row)Mask Pattern.
 rewrite(low_low _(erefl true:7<=32))in Low.
 have Decoded:E.is_bru(Store.acc 14936%num(A.lane_store view))=true.
 { unfold E.is_bru,E.is_branch,E.is_jal,E.is_jalr,E.opcode in Literal|-*. by rewrite Low. }
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(A.lane_store view)))in Shape.
 - rewrite Shape in Decoded. vm_compute in Decoded. discriminate Decoded.
 - case Blocked:(is_zero(Store.acc 41233%num(A.lane_store view)))in Shape.
   + rewrite Shape in Decoded. vm_compute in Decoded. discriminate Decoded.
   + rewrite Shape /E.is_bru /E.is_branch /E.is_jal /E.is_jalr /E.opcode !(low_low _(erefl true:7<=32))in Decoded. exact Decoded.
Qed.
Lemma nonbru_successor pc saved code:~~E.is_bru code ->
 E.normalized_successor pc saved code=low 39(LoFirrtl.addB_ext(low 39 pc)(from_nat 3 4)).
Proof.
 unfold E.normalized_successor,E.is_bru.
 destruct(E.is_branch code),(E.is_jal code),(E.is_jalr code);move=>NonBRU;try discriminate NonBRU;reflexivity.
Qed.
(* expected/reference_match and owner-PC matching below are exactly the
   internal ghost induction goals already declared in Ledger. No new scope. *)
Theorem actual_obligation choices inputs initial before after records expected last:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.nonbru_obligation choices before after expected last.
Proof.
 move=>Init Domain Past Link Eval.
 unfold E.nonbru_obligation,E.opcode_obligation.
 move=>Previous Reset owner receipt Retire Receipt NonBRU OwnerPC.
 have[Valid Raw]:=Fields.actual_fields choices inputs initial before after records owner receipt Past Link Eval Retire Receipt.
 have Future:=S.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have Next:=IMReferenceNonBRUNext.IMReferenceNonBRUNext.actual_next_partition choices _ initial _ after _ Init Domain Future Valid.
 have ReferenceNonBRU:E.is_bru(Store.acc 9773%num(A.lane_store(P.actual choices after)))=false.
 { move/negbTE:NonBRU=>NZ.
   rewrite Raw /E.is_bru /E.is_branch /E.is_jal /E.is_jalr /E.opcode !(low_low _(erefl true:7<=32)). exact NZ. }
 destruct Next as[Next|BRU];last first.
 { have Incompatible:=active_bru_opcode(P.actual choices after)BRU.
   rewrite ReferenceNonBRU in Incompatible. discriminate Incompatible. }
 have Advance:E.advance choices before after expected last=(E.retired_successor receipt,Some receipt).
 { by rewrite/E.advance Reset Retire Receipt. }
 have ResetRef:is_zero(Store.acc 8902%num(A.lane_store(P.actual choices after)))=true.
 { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(P.actual choices after)). exact Reset. }
 have[rv[Store State]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Carry:=IMWeakPCFrontier.IMWeakPCFrontier.reference_carry choices(F.Cycle(P.cycle choices before))(F.Cycle(P.cycle choices before).+1)(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.inputs choices after)(P.states choices after)(P.actual choices before)rv.
 have Cursor:low 39 expected=low 39(Store.acc 14718%num(A.lane_store(P.actual choices after))).
 { rewrite -Store Carry(low_low _(erefl true:39<=64)). exact Previous. }
 have Aligned:low 39(low 39(E.retired_pc receipt))=low 39(Store.acc 14718%num(A.lane_store(P.actual choices after))).
 { by rewrite(low_low _(leqnn 39))OwnerPC Cursor. }
 unfold IMReferenceNonBRUNext.IMReferenceNonBRUNext.sequential_next in Next. rewrite ResetRef in Next.
 unfold E.reference_match. rewrite Advance /= (Fields.successor_formula choices before owner receipt Receipt)(nonbru_successor _ _ _ NonBRU)(low_low _(leqnn 39))Next(low_low _(erefl true:39<=64)).
 exact(BranchPCRFJointResolvedStep.BranchPCRFJointResolvedStep.add_low39 _ _ _ Aligned).
Qed.
Print Assumptions actual_obligation.
End IMPCExpectedNonBRUStep.
