From NutProof Require FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionOrdinaryReferenceIMCOrdinaryActualSelection.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceIMSequentialNext IMNoExceptionActualPoint.
Module IMCExceptionOrdinaryReferenceOrdinaryNonBRUNext.

Local Opaque ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Definition bru_active store:Prop:=exists id,List.In id ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_ids /\is_zero(Store.acc id store)=false.
Definition sequential_next {choices}(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))then
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))(from_nat 3 4))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
(* selected is supplied by actual IM dispatch, never an opcode whitelist in
   supported_run. The same original execution supplies the exception guard. *)
Theorem actual_selected_next choices reset_sample initial whole current records selected:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 (FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\ (is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->is_zero(Store.acc 9772%num (ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->is_zero(Store.acc 14810%num (ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true)) ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 List.In selected ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.sequential_rows ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 sequential_next current.
Proof.
 move=>Init Domain Execution Member Active.
 have Reached:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole current records Execution.
 have Clear:=proj2 Domain.
 exact(ReferenceIMSequentialNext.ReferenceIMSequentialNext.selected_next(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)selected Member Active Clear).
Qed.
(* Whole IM partition, not an extra no-BRU program condition: every actual
   valid retirement has the proved sequential next PC or a real active one
   of the eight BRU guards. Reset remains in the sequential conclusion. *)
Theorem actual_next_partition choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 (FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\ (is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->is_zero(Store.acc 9772%num (ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->is_zero(Store.acc 14810%num (ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true)) ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 low 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=ones 2 ->
 sequential_next current \/bru_active(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Init Domain Execution Valid Encoding.
 have[selected[Member Active]]:=IMCExceptionOrdinaryReferenceIMCOrdinaryActualSelection.IMCExceptionOrdinaryReferenceIMCOrdinaryActualSelection.same_run_selected choices reset_sample initial whole current records Init (proj1 Domain) Execution Valid Encoding.
 case IsBRU:(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected \in ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.bru_ids).
 - right. exists(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected). split;last exact Active.
   exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ IsBRU).
 - left. apply(actual_selected_next choices reset_sample initial whole current records selected Init Domain Execution);last exact Active.
   apply List.filter_In. split;first exact Member. rewrite IsBRU. reflexivity.
Qed.
End IMCExceptionOrdinaryReferenceOrdinaryNonBRUNext.
