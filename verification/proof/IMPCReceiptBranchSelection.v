From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger ReferenceIMActualSelection ReferenceBranchSelection ReferenceSLLWGuardExclusion IMReferenceMemoryNormalization IMNoExceptionActualPoint.
Module IMPCReceiptBranchSelection.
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
Definition guards:=map Branch.guard(iota 0 6).
Lemma branch_flags:all(fun row=>(low 7(G.mask32 row)==ones 7)&&
 (E.is_branch(G.literal32 row)==(B.class_id row \in guards)))IM.im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_index id:List.In id guards ->exists n,n<6 /\Branch.guard n=id.
Proof.
 move=>Member. apply List.in_map_iff in Member as[n[Equal Index]]. exists n. split;last exact Equal.
 cbn[iota List.In]in Index.
 destruct Index as[Same|[Same|[Same|[Same|[Same|[Same|Absent]]]]]];try contradiction;subst n;reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp IM.im_rows B.all_rows guards.
Theorem actual_selected choices inputs initial current records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 9772%num(A.lane_store(P.actual choices current)))=false ->
 E.is_branch(Store.acc 9773%num(A.lane_store(P.actual choices current)))=true ->
 exists n,n<6 /\is_zero(Store.acc(Branch.guard n)(A.lane_store(P.actual choices current)))=false.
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
 have /andP[/eqP Mask /eqP Flag]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ branch_flags Member.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 7(low 32(Store.acc 14936%num(A.lane_store(P.actual choices current))))(G.mask32 row)(G.literal32 row)Mask Pattern.
 rewrite(low_low _(erefl true:7<=32))Decode in Low.
 have Literal:E.is_branch(G.literal32 row)=true.
 { unfold E.is_branch,E.opcode in Kind|-*. by rewrite -Low. }
 rewrite Literal in Flag.
 have InGuards:List.In(B.class_id row)guards.
 { apply(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _). by rewrite -Flag. }
 have[n[Bound ID]]:=guard_index _ InGuards. exists n. split;first exact Bound. by rewrite ID.
Qed.
Print Assumptions actual_selected.
End IMPCReceiptBranchSelection.
