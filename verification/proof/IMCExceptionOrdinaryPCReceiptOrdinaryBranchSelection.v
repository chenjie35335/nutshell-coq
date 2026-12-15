From NutProof Require FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionOrdinaryReferenceIMCOrdinaryActualSelection IMCExceptionReferenceSafe.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger ReferenceBranchSelection ReferenceSLLWGuardExclusion IMNoExceptionActualPoint.
Module IMCExceptionOrdinaryPCReceiptOrdinaryBranchSelection.

Definition guards:=map ReferenceBranchSelection.ReferenceBranchSelection.guard(iota 0 6).
Lemma branch_flags:all(fun row=>(low 7(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)==ones 7)&&
 (IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)==(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row \in guards)))ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_index id:List.In id guards ->exists n,n<6 /\ReferenceBranchSelection.ReferenceBranchSelection.guard n=id.
Proof.
 move=>Member. apply List.in_map_iff in Member as[n[Equal Index]]. exists n. split;last exact Equal.
 cbn[iota List.In]in Index.
 destruct Index as[Same|[Same|[Same|[Same|[Same|[Same|Absent]]]]]];try contradiction;subst n;reflexivity.
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows guards.
Theorem actual_selected choices inputs initial current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 exists n,n<6 /\is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false.
Proof.
 move=>Init Domain Past Valid Kind.
 have Reached:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Past.
 have Unblocked:=IMCExceptionReferenceSafe.IMCExceptionReferenceSafe.reached_unblocked choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))Init Domain Reached.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 cbn zeta in Decode.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))in Decode.
 rewrite Valid Unblocked in Decode.
 have Encoding:low 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=ones 2.
 { have Opcode:=elimT eqP Kind. have Low:=f_equal(low 2)Opcode.
 change(low 2(low 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))=ones 2)in Low.
 by rewrite(low_low _ (erefl true:2<=7))in Low. }
 have[row[Member Active]]:=IMCExceptionOrdinaryReferenceIMCOrdinaryActualSelection.IMCExceptionOrdinaryReferenceIMCOrdinaryActualSelection.same_run_selected choices _ initial _ current records Init Domain Past Valid Encoding.
 have RM:=proj1(List.Forall_forall _ _)ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.members row Member.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.identities Member.
 move/eqP:Identity=>Identity.
 have Pattern:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern row(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)RM ltac:(rewrite Identity;exact Active).
 have /andP[/eqP Mask /eqP Flag]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ branch_flags Member.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 7(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)Mask Pattern.
 rewrite(low_low _(erefl true:7<=32))Decode in Low.
 have Literal:IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)=true.
 { unfold IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode in Kind|-*. by rewrite -Low. }
 rewrite Literal in Flag.
 have InGuards:List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)guards.
 { apply(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _). by rewrite -Flag. }
 have[n[Bound ID]]:=guard_index _ InGuards. exists n. split;first exact Bound. by rewrite ID.
Qed.
Print Assumptions actual_selected.
End IMCExceptionOrdinaryPCReceiptOrdinaryBranchSelection.
