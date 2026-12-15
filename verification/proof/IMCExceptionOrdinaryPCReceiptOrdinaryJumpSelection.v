From NutProof Require FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionOrdinaryReferenceIMCOrdinaryActualSelection IMCExceptionReferenceSafe.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger ReferenceBranchSelection ReferenceSLLWGuardExclusion IMNoExceptionActualPoint.
Module IMCExceptionOrdinaryPCReceiptOrdinaryJumpSelection.

Definition flag direct word:=if direct then IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal word else IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr word.
Definition guard direct:VarOrder.T:=if direct then 33018%num else 32893%num.
Lemma jump_flags:all(fun row=>(low 7(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)==ones 7)&&
 all(fun direct=>flag direct(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)==(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row==guard direct))[::true;false])ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Theorem actual_selected choices inputs initial current records direct:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 flag direct(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 is_zero(Store.acc(guard direct)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false.
Proof.
 move=>Init Domain Past Valid Kind.
 have Reached:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Past.
 have Unblocked:=IMCExceptionReferenceSafe.IMCExceptionReferenceSafe.reached_unblocked choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))Init Domain Reached.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 cbn zeta in Decode.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))in Decode.
 rewrite Valid Unblocked in Decode.
 have Encoding:low 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=ones 2.
 { destruct direct;cbn[flag IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode]in Kind;
 have Low:=f_equal(low 2)(elimT eqP Kind);rewrite(low_low _ (erefl true:2<=7))in Low;exact Low. }
 have[row[Member Active]]:=IMCExceptionOrdinaryReferenceIMCOrdinaryActualSelection.IMCExceptionOrdinaryReferenceIMCOrdinaryActualSelection.same_run_selected choices _ initial _ current records Init Domain Past Valid Encoding.
 have RM:=proj1(List.Forall_forall _ _)ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.members row Member.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.identities Member.
 move/eqP:Identity=>Identity.
 have Pattern:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern row(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)RM ltac:(rewrite Identity;exact Active).
 have /andP[/eqP Mask Flags]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ jump_flags Member.
 have Flag:flag direct(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)=(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row==guard direct).
 { apply/eqP. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member bool (fun direct=>flag direct(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)==(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row==guard direct))[::true;false] direct Flags ltac:(destruct direct;cbn[List.In];tauto)). }
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 7(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)Mask Pattern.
 rewrite(low_low _(erefl true:7<=32))Decode in Low.
 have Literal:flag direct(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)=true.
 { unfold flag in Kind|-*. destruct direct;unfold IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode in Kind|-*;by rewrite -Low. }
 rewrite Literal in Flag.
 have ID:ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row=guard direct.
 { apply/eqP. exact(Logic.eq_sym Flag). }
 by rewrite -ID.
Qed.
Print Assumptions actual_selected.
End IMCExceptionOrdinaryPCReceiptOrdinaryJumpSelection.
