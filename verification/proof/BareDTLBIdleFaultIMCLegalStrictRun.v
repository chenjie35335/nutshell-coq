From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import BareTLBValidIMCLegalStrictRun DUTMemoryQueryEmptyIdleStep DUTMemoryRequestPipelineRegisters DUTMemoryRequestPipelineRegistersCarry DUTMemoryRequestPipelineInitialFaultClear DUTLSUPFRoute DUTPageFaultSources FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution.
Module BareDTLBIdleFaultIMCLegalStrictRun.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma actual_register_width choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->forall lane,size(Store.acc(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg lane)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width lane.
Proof.
 move=>Execution. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past Link Eval].
 - move=>lane. rewrite(DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view lane Init)size_zeros. reflexivity.
 - destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   move=>lane. exact(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 lane).
Qed.
Theorem actual_idle_fault_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 3 0 /\Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false] /\Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - have Mode:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState Init.
   have Load:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault Init.
   have Store:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault Init.
   exact(conj Mode(conj Load Store)).
 - have Need:=actual_register_width choices initial whole before records Past DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush.
   have Out:=actual_register_width choices initial whole before records Past DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut.
   have Empty:=BareTLBValidIMCLegalStrictRun.BareTLBValidIMCLegalStrictRun.actual_zero choices reset_sample initial whole Initialize Domain before records Past BareTLBValidBindings.BareTLBValidBindings.DataTLB.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width]in Need,Out,IH,Empty|-*.
   have[Mode[Load Store]]:=DUTMemoryQueryEmptyIdleStep.DUTMemoryQueryEmptyIdleStep.idle_empty_next v0 Need Out(proj1 IH)ltac:(rewrite Empty;reflexivity).
   have MCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
   have LCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault.
   have SCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault.
   exact(conj(Logic.eq_trans MCarry Mode)(conj(Logic.eq_trans LCarry Load)(Logic.eq_trans SCarry Store))).
Qed.
Theorem actual_csr_data_pf_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc 43204%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false] /\Store.acc 43202%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>Init Domain current records Execution.
 have[_[Load Store]]:=actual_idle_fault_zero choices reset_sample initial whole Init Domain current records Execution.
 have L:Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1055(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))Load. reflexivity. }
 have T:Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1053(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))Store. reflexivity. }
 have[lp[sp[LP[SP[_[CL CS]]]]]]:=DUTPageFaultSources.DUTPageFaultSources.shared_sources(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 rewrite L in LP. injection LP as LP. subst lp.
 rewrite T in SP. injection SP as SP. subst sp. exact(conj CL CS).
Qed.
End BareDTLBIdleFaultIMCLegalStrictRun.

