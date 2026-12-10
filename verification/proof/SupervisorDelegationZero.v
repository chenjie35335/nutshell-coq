From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require SupervisorDelegationBindings DUTSoftwareCSRTypes DUTSoftwareCSRIMStrictRun DUTLSUMisalignmentStable ParameterizedRFTransitionCone MscratchWriteOwnerSignal MscratchWriteOwnerZero FrontendIMInstructionDomain LoadSynchronizedReceiptExecution.
Module SupervisorDelegationZero.
Module B:=SupervisorDelegationBindings.SupervisorDelegationBindings.
Module T:=DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Theorem actual_deleg_s_zero {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 41891%num(A.lane_store view)=zeros 64 ->
 Store.acc 41893%num(A.lane_store view)=zeros 64 ->
 is_zero(Store.acc 42784%num(A.lane_store view))=true.
Proof.
 move=>InterruptDeleg ExceptionDeleg.
 have TI:=T.field_type view 41891%num ltac:(cbn[T.fields List.In];tauto).
 have TEM:=T.field_type view 41893%num ltac:(cbn[T.fields List.In];tauto).
 have Mux:=V.view_nodes view 43241%num(@Emux VarOrder.T(@Eref VarOrder.T 42657%num)(@Eref VarOrder.T 41891%num)(@Eref VarOrder.T 41893%num))ltac:(member).
 have[DelegType DelegValue]:=P.node_legacy _ _ _ _ _ _ _ Mux Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in DelegType. rewrite TI TEM in DelegType. change(TE.vtyp 43241%num(V.view_types view)=Fuint 64)in DelegType.
 rewrite P.value_mux !P.value_ref in DelegValue. cbn[LoFirrtl.type_of_fexpr]in DelegValue. rewrite TI TEM InterruptDeleg ExceptionDeleg in DelegValue.
 have DelegZero:Store.acc 43241%num(A.lane_store view)=zeros 64.
 { rewrite DelegValue. change(C.fit(Fuint 64)(if ~~is_zero(Store.acc 42657%num(A.lane_store view))then zeros 64 else zeros 64)=zeros 64).
   case:(~~is_zero(Store.acc 42657%num(A.lane_store view)));reflexivity. }
 have[OffsetType _]:=V.view_nodes view 43240%num(@Eprim_unop VarOrder.T(Uextr 3 0)(@Eref VarOrder.T 42795%num))ltac:(member).
 change(TE.vtyp 43240%num(V.view_types view)=Fuint 4)in OffsetType.
 have Shift:=V.view_nodes view 43239%num(@Eprim_binop VarOrder.T Bdshr(@Eref VarOrder.T 43241%num)(@Eref VarOrder.T 43240%num))ltac:(member).
 have[ShiftType ShiftValue]:=P.node_legacy _ _ _ _ _ _ _ Shift Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in ShiftType. rewrite DelegType in ShiftType.
 change(TE.vtyp 43239%num(V.view_types view)=Fuint 64)in ShiftType.
 rewrite value_binary !P.value_ref in ShiftValue. cbn[LoFirrtl.type_of_fexpr]in ShiftValue. rewrite DelegType OffsetType DelegZero in ShiftValue.
 cbn[LoFirrtl.ebinop_op]in ShiftValue. rewrite shrB_zeros in ShiftValue.
 have ShiftZero:Store.acc 43239%num(A.lane_store view)=zeros 64 by exact ShiftValue.
 have Bit:=V.view_nodes view 43238%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 43239%num))ltac:(member).
 have[_ BitValue]:=P.node_legacy _ _ _ _ _ _ _ Bit Logic.eq_refl.
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary P.value_ref in BitValue.
 cbn[LoFirrtl.type_of_fexpr]in BitValue. rewrite ?ShiftType ShiftZero in BitValue.
 have BitZero:is_zero(Store.acc 43238%num(A.lane_store view))=true by rewrite BitValue;vm_compute;reflexivity.
 exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 42784%num 43238%num 43237%num ltac:(member)BitZero).
Qed.
Theorem actual_im_deleg_s_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 42784%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
Proof.
 move=>Init Domain current records Execution. apply actual_deleg_s_zero.
 - exact(DUTSoftwareCSRIMStrictRun.DUTSoftwareCSRIMStrictRun.actual_zero choices reset_sample initial whole Init Domain current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIDeleg).
 - exact(DUTSoftwareCSRIMStrictRun.DUTSoftwareCSRIMStrictRun.actual_zero choices reset_sample initial whole Init Domain current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg).
Qed.
End SupervisorDelegationZero.
Print Assumptions SupervisorDelegationZero.actual_deleg_s_zero.
Print Assumptions SupervisorDelegationZero.actual_im_deleg_s_zero.
