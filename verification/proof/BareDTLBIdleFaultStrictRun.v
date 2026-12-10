From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import BareTLBValidStrictRun DUTMemoryQueryEmptyIdleStep DUTMemoryRequestPipelineRegisters DUTMemoryRequestPipelineRegistersCarry DUTMemoryRequestPipelineInitialFaultClear DUTLSUPFRoute DUTPageFaultSources FrontendIMInstructionDomain LoadSynchronizedReceiptExecution.
Module BareDTLBIdleFaultStrictRun.
Module B:=DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.
Module Carry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.
Module InitReg:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.
Module Q:=BareTLBValidStrictRun.BareTLBValidStrictRun.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Lemma actual_register_width choices initial whole current records:
 S.execution choices initial whole current records ->forall lane,size(Store.acc(B.reg lane)(A.lane_store(P.actual choices current)))=B.width lane.
Proof.
 move=>Execution. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past Link Eval].
 - move=>lane. rewrite(InitReg.first_register_zero choices reset_inputs initial(F.Cycle 0)inputs states view lane Init)size_zeros. reflexivity.
 - destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   move=>lane. exact(Carry.current_width choices(F.Cycle cycle)(F.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 lane).
Qed.
Theorem actual_idle_fault_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 Store.acc 4298%num(A.lane_store(P.actual choices current))=from_nat 3 0 /\Store.acc 4302%num(A.lane_store(P.actual choices current))=[::false] /\Store.acc 4300%num(A.lane_store(P.actual choices current))=[::false].
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - have Mode:=InitReg.first_register_zero choices reset_inputs initial(F.Cycle 0)inputs states view B.WalkState Init.
   have Load:=InitReg.first_register_zero choices reset_inputs initial(F.Cycle 0)inputs states view B.LoadFault Init.
   have Store:=InitReg.first_register_zero choices reset_inputs initial(F.Cycle 0)inputs states view B.StoreFault Init.
   exact(conj Mode(conj Load Store)).
 - have Need:=actual_register_width choices initial whole before records Past B.NeedFlush.
   have Out:=actual_register_width choices initial whole before records Past B.AlreadyOut.
   have Empty:=Q.actual_zero choices reset_sample initial whole Initialize Domain before records Past BareTLBValidBindings.BareTLBValidBindings.DataTLB.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[P.point_of P.actual B.reg B.width]in Need,Out,IH,Empty|-*.
   have[Mode[Load Store]]:=DUTMemoryQueryEmptyIdleStep.DUTMemoryQueryEmptyIdleStep.idle_empty_next v0 Need Out(proj1 IH)ltac:(rewrite Empty;reflexivity).
   have MCarry:=Carry.current_carry choices(F.Cycle cycle)(F.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 B.WalkState.
   have LCarry:=Carry.current_carry choices(F.Cycle cycle)(F.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 B.LoadFault.
   have SCarry:=Carry.current_carry choices(F.Cycle cycle)(F.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 B.StoreFault.
   exact(conj(Logic.eq_trans MCarry Mode)(conj(Logic.eq_trans LCarry Load)(Logic.eq_trans SCarry Store))).
Qed.
Theorem actual_csr_data_pf_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 Store.acc 43204%num(A.lane_store(P.actual choices current))=[::false] /\Store.acc 43202%num(A.lane_store(P.actual choices current))=[::false].
Proof.
 move=>Init Domain current records Execution.
 have[_[Load Store]]:=actual_idle_fault_zero choices reset_sample initial whole Init Domain current records Execution.
 have L:Store.acc 1055%num(A.lane_store(P.actual choices current))=[::false].
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1055(P.actual choices current))(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643(P.actual choices current))Load. reflexivity. }
 have T:Store.acc 1053%num(A.lane_store(P.actual choices current))=[::false].
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1053(P.actual choices current))(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642(P.actual choices current))Store. reflexivity. }
 have[lp[sp[LP[SP[_[CL CS]]]]]]:=DUTPageFaultSources.DUTPageFaultSources.shared_sources(P.actual choices current).
 rewrite L in LP. injection LP as LP. subst lp.
 rewrite T in SP. injection SP as SP. subst sp. exact(conj CL CS).
Qed.
End BareDTLBIdleFaultStrictRun.
Print Assumptions BareDTLBIdleFaultStrictRun.actual_idle_fault_zero.
Print Assumptions BareDTLBIdleFaultStrictRun.actual_csr_data_pf_zero.
