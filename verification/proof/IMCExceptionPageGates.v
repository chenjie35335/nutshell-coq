From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require Import DUTMisalignmentExceptionBindings CSRNoExceptionWriterCauses CSRNoExceptionWriterBindings DUTMisalignmentException DUTPageFaultSources DUTPageFaultExceptionBindings DUTLSUPFRoute BareDTLBIdleFaultIMCLegalStrictRun FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution ParameterizedRFTransitionCone MscratchWriteOwnerZero MscratchWriteOwnerSignal.
From NutProof Require IMCExceptionEventDelay.
Module IMCExceptionPageGates.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.pending;cbn[CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.statements List.In];tauto.
Ltac mismember:=apply DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_pending;cbn[DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_statements List.In];tauto.
Ltac pfmember:=apply DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_pending;cbn[DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_statements List.In];tauto.
Section Actual.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (reset_sample:seq(VarOrder.T*bits)) (initial:LoCircuit.LoCircuit.circuit_state)
 (whole:seq(seq(VarOrder.T*bits))).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Domain:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Theorem data_clear current records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc 43129%num(lane_store(actual choices current))=[::false] /\
 Store.acc 43127%num(lane_store(actual choices current))=[::false].
Proof.
 move=>Execution.
 have[_[Load Store]]:=BareDTLBIdleFaultIMCLegalStrictRun.BareDTLBIdleFaultIMCLegalStrictRun.actual_idle_fault_zero choices reset_sample initial whole Init Domain current records Execution.
 pose view:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current.
 have L1055:Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1055 view)(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 view)Load. reflexivity. }
 have S1053:Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1053 view)(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 view)Store. reflexivity. }
 have E1056:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1056%num 1055%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 1056%num Logic.eq_refl).
 have Z1056:Store.acc 1056%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E1056 L1055.
 have E7942:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7942%num 1056%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 7942%num Logic.eq_refl).
 have Z7942:Store.acc 7942%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E7942 Z1056.
 have E41490:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41490%num 7942%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 41490%num Logic.eq_refl).
 have Z41490:Store.acc 41490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E41490 Z7942.
 have E43129:=DUTPageFaultSources.DUTPageFaultSources.node_reference view 43129%num 41490%num ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 41490%num Logic.eq_refl).
 have Z43129:Store.acc 43129%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E43129 Z41490.
 have E1054:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1054%num 1053%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 1054%num Logic.eq_refl).
 have Z1054:Store.acc 1054%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E1054 S1053.
 have E7941:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7941%num 1054%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 7941%num Logic.eq_refl).
 have Z7941:Store.acc 7941%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E7941 Z1054.
 have E41489:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41489%num 7941%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 41489%num Logic.eq_refl).
 have Z41489:Store.acc 41489%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E41489 Z7941.
 have E43127:=DUTPageFaultSources.DUTPageFaultSources.node_reference view 43127%num 41489%num ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 41489%num Logic.eq_refl).
 have Z43127:Store.acc 43127%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E43127 Z41489.
 exact(conj Z43129 Z43127).
Qed.
Theorem page_gate current records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 43130%num(lane_store(actual choices current)))=true ->
 is_zero(Store.acc 43618%num(lane_store(actual choices current)))=true.
Proof.
 move=>Execution Instr.
 have [Load Store]:=data_clear current records Execution.
 pose view:=actual choices current.
 have TL:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow1 43129%num Logic.eq_refl.
 have TS:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow1 43127%num Logic.eq_refl.
 have[TB _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43654%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41517%num)(@Eref VarOrder.T 41543%num))ltac:(member).
 cbn[LoFirrtl.type_of_fexpr]in TB. rewrite(CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.field_type view 41517%num(Fuint 1)ltac:(cbn[CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.fields List.In];tauto))(CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.field_type view 41543%num(Fuint 1)ltac:(cbn[CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.fields List.In];tauto))in TB.
 have[TI _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43130%num(@Eref VarOrder.T 43654%num)ltac:(member).
 cbn[LoFirrtl.type_of_fexpr]in TI. rewrite TB in TI.
 have NodeL:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43653%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 43130%num)(@Eref VarOrder.T 43129%num))ltac:(member).
 have TBoth:=proj1 NodeL. cbn[LoFirrtl.type_of_fexpr]in TBoth. rewrite TI TL in TBoth.
 have ZL:=CSRNoExceptionWriterCauses.CSRNoExceptionWriterCauses.bor_zero view 43653%num 43130%num 43129%num TI TL Instr ltac:(rewrite Load;reflexivity)NodeL.
 have PFZero:=CSRNoExceptionWriterCauses.CSRNoExceptionWriterCauses.bor_zero view 43618%num 43653%num 43127%num TBoth TS ZL ltac:(rewrite Store;reflexivity)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43618%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 43653%num)(@Eref VarOrder.T 43127%num))ltac:(member)).
 exact PFZero.
Qed.
Theorem ordinary_page_gate current records phase i1 s1
 (wb:edge_view choices phase (states choices current) i1 s1):
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 1297%num(lane_store(actual choices current)))=true ->
 ~~is_zero(Store.acc 41924%num(lane_store wb))=false ->
 is_zero(Store.acc 43618%num(lane_store(actual choices current)))=true.
Proof.
 move=>Execution Reset Quiet.
 have [_ Active]:=IMCExceptionEventDelay.IMCExceptionEventDelay.wb_normal (actual choices current) wb Reset Quiet.
 apply(page_gate current records Execution).
 apply(CSRNoExceptionWriterCauses.CSRNoExceptionWriterCauses.instruction_pf_clear (actual choices current)).
 - move=>_ Valid. exact(proj1 (Active Valid)).
 - by rewrite(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal (actual choices current)).
Qed.
End Actual.
End IMCExceptionPageGates.
