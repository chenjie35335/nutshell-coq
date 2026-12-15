From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion LoExpressionFacts.
From NutProof Require DUTSoftwareCSRClockHold DUTSoftwareCSRBindings CSRSoftwareWriteBaseZero
 DUTIMCLegalCSRNonwrite FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution
 ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone ReferenceSoftwareCSRBindings
 ReferenceSoftwareCSRIMCLegalZeroStep SupervisorDelegationBindings DUTSoftwareCSRTypes
 DUTLSUMisalignmentStable MscratchWriteOwnerSignal MscratchWriteOwnerZero.
From NutProof Require IMCExceptionInstructionRun.
Module IMCExceptionCSRRun.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

Theorem state_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall kind,Store.acc(DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.reg kind)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64 /\
 Store.acc(DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target kind true)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>kind. split.
   + exact(DUTSoftwareCSRClockHold.DUTSoftwareCSRClockHold.first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view kind false Init).
   + exact(DUTSoftwareCSRClockHold.DUTSoftwareCSRClockHold.first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view kind true Init).
 - have Nonwrite:=IMCExceptionInstructionRun.IMCExceptionInstructionRun.actual_nonwrite choices reset_sample initial whole Initialize Domain before records Past.
   have Clear:=CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before) Nonwrite.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores]in IH,Clear|-*.
   move=>kind.
   exact(DUTSoftwareCSRClockHold.DUTSoftwareCSRClockHold.adjacent_zero choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 kind Clear(proj1(IH kind))).
Qed.
Theorem actual_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall kind,Store.acc(DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.reg kind)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Init Domain current records Execution kind.
 exact(proj1(state_zero choices reset_sample initial whole Init Domain current records Execution kind)).
Qed.
(* Use DUTSoftwareCSRClockHold for the DUT and the existing reference
   step semantics for the reference, independently. *)
Theorem reference_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall k,Store.acc(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k. exact(ReferenceSoftwareCSRIMCLegalZeroStep.ReferenceSoftwareCSRIMCLegalZeroStep.first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view k Init).
 - have[_ RawIM]:=IMCExceptionInstructionRun.IMCExceptionInstructionRun.valid_imc_at_point choices reset_sample initial whole Initialize Domain before records Past.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in IH,RawIM|-*. move=>k.
   have Next:=ReferenceSoftwareCSRIMCLegalZeroStep.ReferenceSoftwareCSRIMCLegalZeroStep.next_zero v0 k ltac:(rewrite(IH k);exact(zeros_is_zero 64))RawIM.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.reg k)64 8903%num(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.decl_prefix k)(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.decl_suffix k)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.decl_split k)(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.decl_after k)(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.pending_frame k).
   by rewrite Carry Next.
Qed.
(* The local delegation circuit from SupervisorDelegationIMCLegalZero. *)
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply SupervisorDelegationBindings.SupervisorDelegationBindings.pending;cbn[SupervisorDelegationBindings.SupervisorDelegationBindings.statements List.In];tauto.
Theorem actual_deleg_s_zero {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41891%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 41893%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 is_zero(Store.acc 42784%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>InterruptDeleg ExceptionDeleg.
 have TI:=DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.field_type view 41891%num ltac:(cbn[DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.fields List.In];tauto).
 have TEM:=DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.field_type view 41893%num ltac:(cbn[DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.fields List.In];tauto).
 have Mux:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43241%num(@Emux VarOrder.T(@Eref VarOrder.T 42657%num)(@Eref VarOrder.T 41891%num)(@Eref VarOrder.T 41893%num))ltac:(member).
 have[DelegType DelegValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Mux Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in DelegType. rewrite TI TEM in DelegType. change(TE.vtyp 43241%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in DelegType.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in DelegValue. cbn[LoFirrtl.type_of_fexpr]in DelegValue. rewrite TI TEM InterruptDeleg ExceptionDeleg in DelegValue.
 have DelegZero:Store.acc 43241%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
 { rewrite DelegValue. change(LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 42657%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 64 else zeros 64)=zeros 64).
   case:(~~is_zero(Store.acc 42657%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. }
 have[OffsetType _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43240%num(@Eprim_unop VarOrder.T(Uextr 3 0)(@Eref VarOrder.T 42795%num))ltac:(member).
 change(TE.vtyp 43240%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in OffsetType.
 have Shift:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43239%num(@Eprim_binop VarOrder.T Bdshr(@Eref VarOrder.T 43241%num)(@Eref VarOrder.T 43240%num))ltac:(member).
 have[ShiftType ShiftValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Shift Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in ShiftType. rewrite DelegType in ShiftType.
 change(TE.vtyp 43239%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in ShiftType.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in ShiftValue. cbn[LoFirrtl.type_of_fexpr]in ShiftValue. rewrite DelegType OffsetType DelegZero in ShiftValue.
 cbn[LoFirrtl.ebinop_op]in ShiftValue. rewrite shrB_zeros in ShiftValue.
 have ShiftZero:Store.acc 43239%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 by exact ShiftValue.
 have Bit:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43238%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 43239%num))ltac:(member).
 have[_ BitValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Bit Logic.eq_refl.
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in BitValue.
 cbn[LoFirrtl.type_of_fexpr]in BitValue. rewrite ?ShiftType ShiftZero in BitValue.
 have BitZero:is_zero(Store.acc 43238%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite BitValue;vm_compute;reflexivity.
 exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 42784%num 43238%num 43237%num ltac:(member)BitZero).
Qed.
Theorem actual_imc_deleg_s_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 42784%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
Proof.
 move=>Init Domain current records Execution. apply actual_deleg_s_zero.
 - exact(actual_zero choices reset_sample initial whole Init Domain current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIDeleg).
 - exact(actual_zero choices reset_sample initial whole Init Domain current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg).
Qed.
Print Assumptions actual_zero.
Print Assumptions reference_zero.
Print Assumptions actual_imc_deleg_s_zero.
End IMCExceptionCSRRun.
