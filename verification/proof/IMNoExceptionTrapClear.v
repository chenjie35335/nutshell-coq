From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import LoExpressionFacts.
From NutProof Require IMNoExceptionActualPoint IMNoExceptionExecutionDomain IMInterruptPayloadStrictRun DUTTrapRedirect DUTTrapRedirectBindings ParameterizedRFTransitionCone MscratchWriteOwnerSignal MscratchWriteOwnerZero UIntBitwiseZero MscratchPhaseControl.
Module IMNoExceptionTrapClear.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module At:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.
Module IRQ:=IMInterruptPayloadStrictRun.IMInterruptPayloadStrictRun.
Module B:=DUTTrapRedirectBindings.DUTTrapRedirectBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Point:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.control_equation_pending;cbn[B.control_equation_statements List.In];tauto.
Theorem local_trap_clear{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.dut_clear(A.lane_store view) ->Store.acc 42657%num(A.lane_store view)=[::false] ->
 is_zero(Store.acc 41544%num(A.lane_store view))=true ->is_zero(Store.acc 42680%num(A.lane_store view))=true.
Proof.
 move=>Clear IRQZero Reset.
 have RootReset:is_zero(Store.acc 1297%num(A.lane_store view))=true.
 { rewrite -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal view). exact Reset. }
 have[ExcType _]:=V.view_nodes view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(member).
 change(TE.vtyp 42038%num(V.view_types view)=Fuint 1)in ExcType.
 have[TI _]:=V.view_nodes view 42657%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43327%num))ltac:(member).
 change(TE.vtyp 42657%num(V.view_types view)=Fuint 1)in TI.
 have TV:=DUTTrapRedirect.DUTTrapRedirect.frontier_type view 41496%num(Fuint 1)ltac:(cbn[B.frontier List.In];tauto).
 have Or:=V.view_nodes view 43246%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 42038%num)(@Eref VarOrder.T 42657%num))ltac:(member).
 have[TO OrValue]:=P.node_legacy _ _ _ _ _ _ _ Or Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TO. rewrite ExcType TI in TO.
 have Gate:=V.view_nodes view 42680%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 43246%num)(@Eref VarOrder.T 41496%num))ltac:(member).
 case Valid:(is_zero(Store.acc 41496%num(A.lane_store view))).
 - have[_ Value]:=P.node_legacy _ _ _ _ _ _ _ Gate Logic.eq_refl.
   rewrite value_binary !P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TO TV in Value.
   rewrite Value. apply W.zero_fit. exact(W.zero_band_uint_right _ _ _ _ Valid).
 - have NoRaise:=Clear RootReset Valid.
   rewrite value_binary !P.value_ref in OrValue. cbn[LoFirrtl.type_of_fexpr]in OrValue. rewrite ExcType TI in OrValue.
   have ZeroOr:is_zero(Store.acc 43246%num(A.lane_store view))=true.
   { rewrite OrValue. apply W.zero_fit.
     change(is_zero(orB(zext 0(Store.acc 42038%num(A.lane_store view)))(zext 0(Store.acc 42657%num(A.lane_store view))))=true).
     by rewrite !zext0 UIntBitwiseZero.UIntBitwiseZero.or_zero_test NoRaise IRQZero. }
   exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 42680%num 43246%num 41496%num ltac:(member)ZeroOr).
Qed.
Theorem actual_trap_clear choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 is_zero(Store.acc 41544%num(A.lane_store(Point.actual choices current)))=true ->is_zero(Store.acc 42680%num(A.lane_store(Point.actual choices current)))=true.
Proof.
 move=>Init Domain current records Execution Reset.
 have Clear:=At.dut_clear choices initial whole current records Domain Execution.
 have NoIRQ:=IRQ.raise_intr_zero choices reset_sample initial whole Init(D.im_domain choices initial whole Domain)current records Execution.
 exact(local_trap_clear(Point.actual choices current)Clear NoIRQ Reset).
Qed.
End IMNoExceptionTrapClear.
Print Assumptions IMNoExceptionTrapClear.actual_trap_clear.
