From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero BareDTLBIdleFaultIMCLegalStrictRun FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution.
From NutTLBAddresses Require FieldBindings FieldPayload.
Module FieldRun.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem first_zero choices reset_inputs initial phase inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(FieldBindings.FieldBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros(FieldBindings.FieldBindings.width k).
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(FieldBindings.FieldBindings.reg k)(FieldBindings.FieldBindings.width k)(FieldBindings.FieldBindings.clock k)(FieldBindings.FieldBindings.decl_prefix k)(FieldBindings.FieldBindings.decl_suffix k)Logic.eq_refl(FieldBindings.FieldBindings.decl_split k)(FieldBindings.FieldBindings.decl_after k)(FieldBindings.FieldBindings.pending_frame k)Init.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view(FieldBindings.FieldBindings.reg k)(FieldBindings.FieldBindings.width k)(FieldBindings.FieldBindings.clock k)(FieldBindings.FieldBindings.decl_prefix k)(FieldBindings.FieldBindings.decl_suffix k)state Root(FieldBindings.FieldBindings.decl_split k)(FieldBindings.FieldBindings.decl_after k)(FieldBindings.FieldBindings.pending_frame k).
 by rewrite Carry Next.
Qed.
Lemma next_zero{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 Store.acc(FieldBindings.FieldBindings.reg k)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros(FieldBindings.FieldBindings.width k).
Proof.
 move=>Mode. have NextZero:=FieldPayload.FieldPayload.payload_zero view k Mode.
 have[word[Value Saved]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(FieldBindings.FieldBindings.reg k)(FieldBindings.FieldBindings.width k)(FieldBindings.FieldBindings.clock k)(FieldBindings.FieldBindings.decl_prefix k)(FieldBindings.FieldBindings.decl_suffix k)(FieldBindings.FieldBindings.drive_prefix k)(FieldBindings.FieldBindings.drive_suffix k)(FieldBindings.FieldBindings.driver k)(FieldBindings.FieldBindings.decl_split k)(FieldBindings.FieldBindings.drive_split k)(FieldBindings.FieldBindings.is_reg k)(FieldBindings.FieldBindings.decl_before k)(FieldBindings.FieldBindings.decl_after k)(FieldBindings.FieldBindings.drive_after k).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(FieldBindings.FieldBindings.driver k)choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody(FieldBindings.FieldBindings.reg k))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct k;reflexivity))in Value.
 injection Value as Same. rewrite -Same in Saved.
 have Zero:is_zero(LoCircuit.LoCircuit.value(FieldBindings.FieldBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { unfold FieldBindings.FieldBindings.driver. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal. cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp(FieldBindings.FieldBindings.next_node k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));case:(is_zero(Store.acc(FieldBindings.FieldBindings.reset k)(ActualRegisterLane.ActualRegisterLane.lane_store view)));try reflexivity;
   first[exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ NextZero)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ NextZero)|apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext;reflexivity|apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext;reflexivity]. }
 have Fitted:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint (FieldBindings.FieldBindings.width k))_ Zero.
 have Width:size(LoCircuit.LoCircuit.fit(Fuint (FieldBindings.FieldBindings.width k))(LoCircuit.LoCircuit.value(FieldBindings.FieldBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))= FieldBindings.FieldBindings.width k by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Result:=is_zero_zeros Fitted. rewrite Width in Result. exact(Logic.eq_trans Saved Result).
Qed.
Theorem actual_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->forall k,Store.acc(FieldBindings.FieldBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros(FieldBindings.FieldBindings.width k).
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k. exact(first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view k Init).
 - have Mode:=proj1(BareDTLBIdleFaultIMCLegalStrictRun.BareDTLBIdleFaultIMCLegalStrictRun.actual_idle_fault_zero choices reset_sample initial whole Initialize Domain before records Past).
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in Mode,IH|-*. move=>k.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(FieldBindings.FieldBindings.reg k)(FieldBindings.FieldBindings.width k)(FieldBindings.FieldBindings.clock k)(FieldBindings.FieldBindings.decl_prefix k)(FieldBindings.FieldBindings.decl_suffix k)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(FieldBindings.FieldBindings.decl_split k)(FieldBindings.FieldBindings.decl_after k)(FieldBindings.FieldBindings.pending_frame k).
   rewrite Carry. exact(next_zero v0 k Mode).
Qed.
End FieldRun.
