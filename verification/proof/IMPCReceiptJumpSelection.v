From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger ReferenceIMActualSelection ReferenceBranchSelection ReferenceSLLWGuardExclusion IMReferenceMemoryNormalization IMNoExceptionActualPoint.
Module IMPCReceiptJumpSelection.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module IM:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module Branch:=ReferenceBranchSelection.ReferenceBranchSelection.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Definition flag direct word:=if direct then E.is_jal word else E.is_jalr word.
Definition guard direct:VarOrder.T:=if direct then 33018%num else 32893%num.
Lemma jump_flags:all(fun row=>(low 7(G.mask32 row)==ones 7)&&
 all(fun direct=>flag direct(G.literal32 row)==(B.class_id row==guard direct))[::true;false])IM.im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp IM.im_rows B.all_rows.
Theorem actual_selected choices inputs initial current records direct:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 9772%num(A.lane_store(P.actual choices current)))=false ->
 flag direct(Store.acc 9773%num(A.lane_store(P.actual choices current)))=true ->
 is_zero(Store.acc(guard direct)(A.lane_store(P.actual choices current)))=false.
Proof.
 move=>Init Domain Past Valid Kind.
 have Reached:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Past.
 have Unblocked:=IMReferenceMemoryNormalization.IMReferenceMemoryNormalization.reached_unblocked choices inputs initial(P.cycle choices current)(A.lane_store(P.actual choices current))Init Domain Reached.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode(P.actual choices current).
 cbn zeta in Decode.
 change(Store.acc 14936%num(A.lane_store(P.actual choices current))=if is_zero(Store.acc 9772%num(A.lane_store(P.actual choices current)))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(A.lane_store(P.actual choices current))then from_nat 32 19 else Store.acc 9773%num(A.lane_store(P.actual choices current)))in Decode.
 rewrite Valid Unblocked in Decode.
 have[row[Member Active]]:=ReferenceIMActualSelection.ReferenceIMActualSelection.same_run_selected choices _ initial _ current records Init Domain Past Valid.
 have RM:=proj1(List.Forall_forall _ _)IM.members row Member.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ IM.identities Member.
 move/eqP:Identity=>Identity.
 have Pattern:=G.selected_pattern row(P.actual choices current)RM ltac:(rewrite Identity;exact Active).
 have /andP[/eqP Mask Flags]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ jump_flags Member.
 have Flag:flag direct(G.literal32 row)=(B.class_id row==guard direct).
 { apply/eqP. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member bool (fun direct=>flag direct(G.literal32 row)==(B.class_id row==guard direct))[::true;false] direct Flags ltac:(destruct direct;cbn[List.In];tauto)). }
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 7(low 32(Store.acc 14936%num(A.lane_store(P.actual choices current))))(G.mask32 row)(G.literal32 row)Mask Pattern.
 rewrite(low_low _(erefl true:7<=32))Decode in Low.
 have Literal:flag direct(G.literal32 row)=true.
 { unfold flag in Kind|-*. destruct direct;unfold E.is_jal,E.is_jalr,E.opcode in Kind|-*;by rewrite -Low. }
 rewrite Literal in Flag.
 have ID:B.class_id row=guard direct.
 { apply/eqP. exact(Logic.eq_sym Flag). }
 by rewrite -ID.
Qed.
Print Assumptions actual_selected.
End IMPCReceiptJumpSelection.
