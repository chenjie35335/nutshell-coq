From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMCLegalInstructionDomain FrontendIMCStrictJointRun IMCNoExceptionExecutionDomain IMCNoExceptionActualPoint ReferenceIMCLegalActiveSelection ReferenceFrontendIMCActualSelection ReferenceFrontendIMGuards ReferenceMemoryInstructionView IMNoExceptionMemoryReachedPoint.
Module IMCLegalReferenceActualSelection.
Definition selected store:Prop:=
 (exists r,List.In r ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows /\is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)store)=false) \/
 (exists f,List.In f FrontendIMCFamilyCoverage.FrontendIMCFamilyCoverage.families /\is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(ReferenceFrontendIMCActualSelection.ReferenceFrontendIMCActualSelection.reference_row f))store)=false).
Lemma existing_class_coverage:all(fun r=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r \in map(fun f=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(ReferenceFrontendIMCActualSelection.ReferenceFrontendIMCActualSelection.reference_row f))FrontendIMCFamilyCoverage.FrontendIMCFamilyCoverage.families)ReferenceIMCLegalActiveSelection.ReferenceIMCLegalActiveSelection.normal_rows=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ReferenceIMCLegalActiveSelection.ReferenceIMCLegalActiveSelection.normal_rows.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_selected:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->selected(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>[IM|C] Valid Clear.
 - have Original:=ReferenceIMCLegalActiveSelection.ReferenceIMCLegalActiveSelection.clear_is_unblocked view Valid Clear.
   have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
   rewrite Valid Original in Shape.
   have Decoded:FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite Shape. exact(proj2(FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_low32 _)IM). }
   left. exact(ReferenceFrontendIMGuards.ReferenceFrontendIMGuards.decoded_selected view Decoded).
 - have[r[Member Active]]:=ReferenceIMCLegalActiveSelection.ReferenceIMCLegalActiveSelection.actual_normal_selection view C Valid Clear.
   have Mapped:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ existing_class_coverage Member.
   have InMap:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Mapped.
   apply List.in_map_iff in InMap as[f[Same Family]]. right. exists f. split;first exact Family. by rewrite Same.
Qed.
End Actual.
Theorem at_point choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->selected(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Init Support current records Execution Reset Valid.
 have[_ Allowed]:=FrontendIMCStrictJointRun.FrontendIMCStrictJointRun.valid_imc_at_point choices reset_sample initial whole Init(IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.imc_domain choices initial whole Support)current records Execution.
 have Clear:=IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reference_clear choices initial whole current records Support Execution.
 exact(actual_selected(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(Allowed Valid)Valid(Clear Reset Valid)).
Qed.
Theorem at_reached choices inputs initial id source:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 is_zero(Store.acc 8902%num source)=true ->is_zero(Store.acc 9772%num source)=false ->selected source.
Proof.
 move=>Init Support Reached Reset Valid.
 have[current[records[Execution[Cycle Source]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial id source Init Reached.
 rewrite Source in Reset Valid |-*. exact(at_point choices _ initial _ Init Support current records Execution Reset Valid).
Qed.
End IMCLegalReferenceActualSelection.
