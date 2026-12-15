From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import BareTLBValidBindings BareTLBValidLocal RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero DUTSoftwareCSRIMCLegalStrictRun FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution.
Module BareTLBValidIMCLegalStrictRun.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem first_zero choices reset_inputs initial phase inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(BareTLBValidBindings.BareTLBValidBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(BareTLBValidBindings.BareTLBValidBindings.reg k)1(BareTLBValidBindings.BareTLBValidBindings.clock k)(BareTLBValidBindings.BareTLBValidBindings.decl_prefix k)(BareTLBValidBindings.BareTLBValidBindings.decl_suffix k)Logic.eq_refl(BareTLBValidBindings.BareTLBValidBindings.decl_split k)(BareTLBValidBindings.BareTLBValidBindings.decl_after k)(BareTLBValidBindings.BareTLBValidBindings.pending_frame k)Init.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view(BareTLBValidBindings.BareTLBValidBindings.reg k)1(BareTLBValidBindings.BareTLBValidBindings.clock k)(BareTLBValidBindings.BareTLBValidBindings.decl_prefix k)(BareTLBValidBindings.BareTLBValidBindings.decl_suffix k)state Root(BareTLBValidBindings.BareTLBValidBindings.decl_split k)(BareTLBValidBindings.BareTLBValidBindings.decl_after k)(BareTLBValidBindings.BareTLBValidBindings.pending_frame k).
 by rewrite Carry Next.
Qed.
Lemma next_zero{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->Store.acc(BareTLBValidBindings.BareTLBValidBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc(BareTLBValidBindings.BareTLBValidBindings.reg k)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>SATP Current. have NextZero:=BareTLBValidLocal.BareTLBValidLocal.next_payload_zero view k SATP Current.
 have[word[Value Saved]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(BareTLBValidBindings.BareTLBValidBindings.reg k)1(BareTLBValidBindings.BareTLBValidBindings.clock k)(BareTLBValidBindings.BareTLBValidBindings.decl_prefix k)(BareTLBValidBindings.BareTLBValidBindings.decl_suffix k)(BareTLBValidBindings.BareTLBValidBindings.drive_prefix k)(BareTLBValidBindings.BareTLBValidBindings.drive_suffix k)(BareTLBValidBindings.BareTLBValidBindings.driver k)(BareTLBValidBindings.BareTLBValidBindings.decl_split k)(BareTLBValidBindings.BareTLBValidBindings.drive_split k)(BareTLBValidBindings.BareTLBValidBindings.is_reg k)(BareTLBValidBindings.BareTLBValidBindings.decl_before k)(BareTLBValidBindings.BareTLBValidBindings.decl_after k)(BareTLBValidBindings.BareTLBValidBindings.drive_after k).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(BareTLBValidBindings.BareTLBValidBindings.driver k)choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody(BareTLBValidBindings.BareTLBValidBindings.reg k))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct k;reflexivity))in Value.
 injection Value as Same. rewrite -Same in Saved.
 have Zero:is_zero(LoCircuit.LoCircuit.value(BareTLBValidBindings.BareTLBValidBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { unfold BareTLBValidBindings.BareTLBValidBindings.driver. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal. cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp(BareTLBValidBindings.BareTLBValidBindings.next_node k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));case:(is_zero(Store.acc(BareTLBValidBindings.BareTLBValidBindings.reset k)(ActualRegisterLane.ActualRegisterLane.lane_store view)));try reflexivity;
   first[exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ NextZero)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ NextZero)|apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext;reflexivity|apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext;reflexivity]. }
 have Fitted:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 1)_ Zero.
 have Width:size(LoCircuit.LoCircuit.fit(Fuint 1)(LoCircuit.LoCircuit.value(BareTLBValidBindings.BareTLBValidBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))= 1 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Result:=is_zero_zeros Fitted. rewrite Width in Result. exact(Logic.eq_trans Saved Result).
Qed.
Theorem actual_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->forall k,Store.acc(BareTLBValidBindings.BareTLBValidBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k. exact(first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view k Init).
 - have SATP:=DUTSoftwareCSRIMCLegalStrictRun.DUTSoftwareCSRIMCLegalStrictRun.actual_zero choices reset_sample initial whole Initialize Domain before records Past DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in SATP,IH|-*. move=>k.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(BareTLBValidBindings.BareTLBValidBindings.reg k)1(BareTLBValidBindings.BareTLBValidBindings.clock k)(BareTLBValidBindings.BareTLBValidBindings.decl_prefix k)(BareTLBValidBindings.BareTLBValidBindings.decl_suffix k)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(BareTLBValidBindings.BareTLBValidBindings.decl_split k)(BareTLBValidBindings.BareTLBValidBindings.decl_after k)(BareTLBValidBindings.BareTLBValidBindings.pending_frame k).
   rewrite Carry. exact(next_zero v0 k SATP(IH k)).
Qed.
Theorem actual_vm_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->forall k,is_zero(Store.acc(BareTLBValidLocal.BareTLBValidLocal.vm k)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
Proof.
 move=>Init Domain current records Execution k. have SATP:=DUTSoftwareCSRIMCLegalStrictRun.DUTSoftwareCSRIMCLegalStrictRun.actual_zero choices reset_sample initial whole Init Domain current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp.
 exact(proj2(BareTLBValidLocal.BareTLBValidLocal.vm_zero(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)k SATP)).
Qed.
End BareTLBValidIMCLegalStrictRun.

