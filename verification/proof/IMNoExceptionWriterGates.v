From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require Import DUTMisalignmentExceptionBindings CSRNoExceptionWriterCauses CSRNoExceptionWriterBindings DUTMisalignmentException DUTPageFaultSources DUTPageFaultExceptionBindings DUTLSUPFRoute BareDTLBIdleFaultStrictRun DUTLSUIMIdleStrictRun IMNoExceptionActualPoint IMNoExceptionExecutionDomain LoadSynchronizedReceiptExecution ParameterizedRFTransitionCone MscratchWriteOwnerZero MscratchWriteOwnerSignal.
Module IMNoExceptionWriterGates.
Module B:=CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.
Module G:=CSRNoExceptionWriterCauses.CSRNoExceptionWriterCauses.
Module PF:=DUTPageFaultSources.DUTPageFaultSources.
Module PB:=DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.
Module M:=DUTMisalignmentException.DUTMisalignmentException.
Module At:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Point:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac mismember:=apply DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_pending;cbn[DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_statements List.In];tauto.
Ltac pfmember:=apply PB.control_equation_pending;cbn[PB.control_equation_statements List.In];tauto.
Theorem actual_flags_clear choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 is_zero(Store.acc 41544%num(A.lane_store(Point.actual choices current)))=true ->
 is_zero(Store.acc 43130%num(A.lane_store(Point.actual choices current)))=true /\
 Store.acc 43129%num(A.lane_store(Point.actual choices current))=[::false] /\Store.acc 43127%num(A.lane_store(Point.actual choices current))=[::false] /\
 Store.acc 44971%num(A.lane_store(Point.actual choices current))=[::false] /\Store.acc 44972%num(A.lane_store(Point.actual choices current))=[::false].
Proof.
 move=>Init Domain current records Execution Reset.
 have Clear:=At.dut_clear choices initial whole current records Domain Execution.
 have Idle:=DUTLSUIMIdleStrictRun.DUTLSUIMIdleStrictRun.actual_idle choices reset_sample initial whole Init(D.im_domain choices initial whole Domain)current records Execution.
 have Instr:=G.instruction_pf_clear(Point.actual choices current)Clear Reset.
 have[MisStore MisLoad]:=G.misalignment_clear(Point.actual choices current)Clear Reset Idle.
 have[_[Load Store]]:=BareDTLBIdleFaultStrictRun.BareDTLBIdleFaultStrictRun.actual_idle_fault_zero choices reset_sample initial whole Init(D.im_domain choices initial whole Domain)current records Execution.
 pose view:=Point.actual choices current.
 have L1055:Store.acc 1055%num(A.lane_store view)=[::false].
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1055 view)(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 view)Load. reflexivity. }
 have S1053:Store.acc 1053%num(A.lane_store view)=[::false].
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1053 view)(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 view)Store. reflexivity. }
 have E1056:=A.lane_reference_connection view 1056%num 1055%num 1 ltac:(pfmember)(PF.field_type view 1056%num Logic.eq_refl).
 have Z1056:Store.acc 1056%num(A.lane_store view)=[::false] by rewrite E1056 L1055.
 have E7942:=A.lane_reference_connection view 7942%num 1056%num 1 ltac:(pfmember)(PF.field_type view 7942%num Logic.eq_refl).
 have Z7942:Store.acc 7942%num(A.lane_store view)=[::false] by rewrite E7942 Z1056.
 have E41490:=A.lane_reference_connection view 41490%num 7942%num 1 ltac:(pfmember)(PF.field_type view 41490%num Logic.eq_refl).
 have Z41490:Store.acc 41490%num(A.lane_store view)=[::false] by rewrite E41490 Z7942.
 have E43129:=PF.node_reference view 43129%num 41490%num ltac:(pfmember)(PF.field_type view 41490%num Logic.eq_refl).
 have Z43129:Store.acc 43129%num(A.lane_store view)=[::false] by rewrite E43129 Z41490.
 have E1054:=A.lane_reference_connection view 1054%num 1053%num 1 ltac:(pfmember)(PF.field_type view 1054%num Logic.eq_refl).
 have Z1054:Store.acc 1054%num(A.lane_store view)=[::false] by rewrite E1054 S1053.
 have E7941:=A.lane_reference_connection view 7941%num 1054%num 1 ltac:(pfmember)(PF.field_type view 7941%num Logic.eq_refl).
 have Z7941:Store.acc 7941%num(A.lane_store view)=[::false] by rewrite E7941 Z1054.
 have E41489:=A.lane_reference_connection view 41489%num 7941%num 1 ltac:(pfmember)(PF.field_type view 41489%num Logic.eq_refl).
 have Z41489:Store.acc 41489%num(A.lane_store view)=[::false] by rewrite E41489 Z7941.
 have E43127:=PF.node_reference view 43127%num 41489%num ltac:(pfmember)(PF.field_type view 41489%num Logic.eq_refl).
 have Z43127:Store.acc 43127%num(A.lane_store view)=[::false] by rewrite E43127 Z41489.
 exact(conj Instr(conj Z43129(conj Z43127(conj MisStore MisLoad)))).
Qed.
Theorem actual_gates_clear choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 is_zero(Store.acc 41544%num(A.lane_store(Point.actual choices current)))=true ->
 is_zero(Store.acc 43618%num(A.lane_store(Point.actual choices current)))=true /\is_zero(Store.acc 43598%num(A.lane_store(Point.actual choices current)))=true.
Proof.
 move=>Init Domain current records Execution Reset.
 have[Instr[Load[Store[MisStore MisLoad]]]]:=actual_flags_clear choices reset_sample initial whole Init Domain current records Execution Reset.
 pose view:=Point.actual choices current.
 have TL:=M.actual_type view 1 PB.targets1 PB.type_flow1 43129%num Logic.eq_refl.
 have TS:=M.actual_type view 1 PB.targets1 PB.type_flow1 43127%num Logic.eq_refl.
 have[TB _]:=V.view_nodes view 43654%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41517%num)(@Eref VarOrder.T 41543%num))ltac:(member).
 cbn[LoFirrtl.type_of_fexpr]in TB. rewrite(B.field_type view 41517%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))(B.field_type view 41543%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))in TB.
 have[TI _]:=V.view_nodes view 43130%num(@Eref VarOrder.T 43654%num)ltac:(member).
 cbn[LoFirrtl.type_of_fexpr]in TI. rewrite TB in TI.
 have NodeL:=V.view_nodes view 43653%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 43130%num)(@Eref VarOrder.T 43129%num))ltac:(member).
 have TBoth:=proj1 NodeL. cbn[LoFirrtl.type_of_fexpr]in TBoth. rewrite TI TL in TBoth.
 have ZL:=G.bor_zero view 43653%num 43130%num 43129%num TI TL Instr ltac:(rewrite Load;reflexivity)NodeL.
 have PFZero:=G.bor_zero view 43618%num 43653%num 43127%num TBoth TS ZL ltac:(rewrite Store;reflexivity)(V.view_nodes view 43618%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 43653%num)(@Eref VarOrder.T 43127%num))ltac:(member)).
 have Z44972:is_zero(Store.acc 44972%num(A.lane_store view))=true by rewrite MisLoad.
 have Z41526:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 41526%num 44972%num ltac:(mismember)Z44972.
 have Z41527:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 41527%num 41526%num ltac:(mismember)Z41526.
 have Z43125:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view 43125%num 41527%num ltac:(member)Z41527.
 have[T43125 _]:=V.view_nodes view 43125%num(@Eref VarOrder.T 41527%num)ltac:(member).
 cbn[LoFirrtl.type_of_fexpr]in T43125. rewrite(M.type1 view 41527%num Logic.eq_refl)in T43125.
 have Z44971:is_zero(Store.acc 44971%num(A.lane_store view))=true by rewrite MisStore.
 have Z41523:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 41523%num 44971%num ltac:(mismember)Z44971.
 have Z41524:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 41524%num 41523%num ltac:(mismember)Z41523.
 have Z43123:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view 43123%num 41524%num ltac:(member)Z41524.
 have[T43123 _]:=V.view_nodes view 43123%num(@Eref VarOrder.T 41524%num)ltac:(member).
 cbn[LoFirrtl.type_of_fexpr]in T43123. rewrite(M.type1 view 41524%num Logic.eq_refl)in T43123.
 have MisZero:=G.bor_zero view 43598%num 43125%num 43123%num T43125 T43123 Z43125 Z43123(V.view_nodes view 43598%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 43125%num)(@Eref VarOrder.T 43123%num))ltac:(member)).
 exact(conj PFZero MisZero).
Qed.
End IMNoExceptionWriterGates.
Print Assumptions IMNoExceptionWriterGates.actual_gates_clear.
