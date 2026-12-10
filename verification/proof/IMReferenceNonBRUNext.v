From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceIMSequentialNext ReferenceIMActualSelection IMNoExceptionActualPoint.
Module IMReferenceNonBRUNext.
Module SeqPC:=ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.
Module Next:=ReferenceIMSequentialNext.ReferenceIMSequentialNext.
Module Sel:=ReferenceIMActualSelection.ReferenceIMActualSelection.
Module Row:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Local Opaque ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows Row.all_rows.
Definition bru_active store:Prop:=exists id,List.In id SeqPC.bru_ids /\is_zero(Store.acc id store)=false.
Definition sequential_next {choices}(current:P.point choices):Prop:=
 Store.acc 9699%num(C.next_registers(V.view_state(P.actual choices current)))=
 if is_zero(Store.acc 8902%num(A.lane_store(P.actual choices current)))then
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(A.lane_store(P.actual choices current)))(from_nat 3 4))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
(* selected is supplied by actual IM dispatch, never an opcode whitelist in
   supported_run. The same original execution supplies the exception guard. *)
Theorem actual_selected_next choices reset_sample initial whole current records selected:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->
 List.In selected SeqPC.sequential_rows ->
 is_zero(Store.acc(Row.class_id selected)(A.lane_store(P.actual choices current)))=false ->
 sequential_next current.
Proof.
 move=>Init Domain Execution Member Active.
 have Reached:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole current records Execution.
 have Clear:=D.reached_reference_clear choices initial whole(P.cycle choices current)(A.lane_store(P.actual choices current))Domain Reached.
 exact(Next.selected_next(P.actual choices current)selected Member Active Clear).
Qed.
(* Whole IM partition, not an extra no-BRU program condition: every actual
   valid retirement has the proved sequential next PC or a real active one
   of the eight BRU guards. Reset remains in the sequential conclusion. *)
Theorem actual_next_partition choices reset_sample initial whole current records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->
 is_zero(Store.acc 9772%num(A.lane_store(P.actual choices current)))=false ->
 sequential_next current \/bru_active(A.lane_store(P.actual choices current)).
Proof.
 move=>Init Domain Execution Valid.
 have[selected[Member Active]]:=Sel.same_run_selected choices reset_sample initial whole current records Init Domain Execution Valid.
 case IsBRU:(Row.class_id selected \in SeqPC.bru_ids).
 - right. exists(Row.class_id selected). split;last exact Active.
   exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ IsBRU).
 - left. apply(actual_selected_next choices reset_sample initial whole current records selected Init Domain Execution);last exact Active.
   apply List.filter_In. split;first exact Member. rewrite IsBRU. reflexivity.
Qed.
Print Assumptions actual_next_partition.
End IMReferenceNonBRUNext.
