From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import LoExpressionFacts.
From NutProof Require IMNoExceptionActualPoint IMNoExceptionExecutionDomain IMInterruptPayloadStrictRun DUTTrapRedirect DUTTrapRedirectBindings ParameterizedRFTransitionCone MscratchWriteOwnerSignal MscratchWriteOwnerZero UIntBitwiseZero MscratchPhaseControl.
Module IMNoExceptionTrapClear.













Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending;cbn[NutProof.DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In];tauto.
Theorem local_trap_clear{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.dut_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->Store.acc 42657%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Clear IRQZero Reset.
 have RootReset:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal view). exact Reset. }
 have[ExcType _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(member).
 change(TE.vtyp 42038%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in ExcType.
 have[TI _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42657%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43327%num))ltac:(member).
 change(TE.vtyp 42657%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in TI.
 have TV:=DUTTrapRedirect.DUTTrapRedirect.frontier_type view 41496%num(Fuint 1)ltac:(cbn[NutProof.DUTTrapRedirectBindings.DUTTrapRedirectBindings.frontier List.In];tauto).
 have Or:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43246%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 42038%num)(@Eref VarOrder.T 42657%num))ltac:(member).
 have[TO OrValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Or Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TO. rewrite ExcType TI in TO.
 have Gate:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42680%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 43246%num)(@Eref VarOrder.T 41496%num))ltac:(member).
 case Valid:(is_zero(Store.acc 41496%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Gate Logic.eq_refl.
   rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TO TV in Value.
   rewrite Value. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ Valid).
 - have NoRaise:=Clear RootReset Valid.
   rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in OrValue. cbn[LoFirrtl.type_of_fexpr]in OrValue. rewrite ExcType TI in OrValue.
   have ZeroOr:is_zero(Store.acc 43246%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite OrValue. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
     change(is_zero(orB(zext 0(Store.acc 42038%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(zext 0(Store.acc 42657%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=true).
     by rewrite !zext0 UIntBitwiseZero.UIntBitwiseZero.or_zero_test NoRaise IRQZero. }
   exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 42680%num 43246%num 41496%num ltac:(member)ZeroOr).
Qed.
Theorem actual_trap_clear choices reset_sample initial whole:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial whole ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
Proof.
 move=>Init Domain current records Execution Reset.
 have Clear:=NutProof.IMNoExceptionActualPoint.IMNoExceptionActualPoint.dut_clear choices initial whole current records Domain Execution.
 have NoIRQ:=NutProof.IMInterruptPayloadStrictRun.IMInterruptPayloadStrictRun.raise_intr_zero choices reset_sample initial whole Init(NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.im_domain choices initial whole Domain)current records Execution.
 exact(local_trap_clear(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Clear NoIRQ Reset).
Qed.
End IMNoExceptionTrapClear.
Print Assumptions IMNoExceptionTrapClear.actual_trap_clear.
