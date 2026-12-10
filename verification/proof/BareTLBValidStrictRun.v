From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import BareTLBValidBindings BareTLBValidLocal RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero DUTSoftwareCSRIMStrictRun FrontendIMInstructionDomain LoadSynchronizedReceiptExecution.
Module BareTLBValidStrictRun.
Module B:=BareTLBValidBindings.BareTLBValidBindings.
Module L:=BareTLBValidLocal.BareTLBValidLocal.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Theorem first_zero choices reset_inputs initial phase inputs states(view:V.edge_view choices phase initial inputs states)k:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(B.reg k)(A.lane_store view)=[::false].
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(B.reg k)1(B.clock k)(B.decl_prefix k)(B.decl_suffix k)Logic.eq_refl(B.decl_split k)(B.decl_after k)(B.pending_frame k)Init.
 have Carry:=A.lane_current_carry view(B.reg k)1(B.clock k)(B.decl_prefix k)(B.decl_suffix k)state Root(B.decl_split k)(B.decl_after k)(B.pending_frame k).
 by rewrite Carry Next.
Qed.
Lemma next_zero{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)k:
 Store.acc 41867%num(A.lane_store view)=zeros 64 ->Store.acc(B.reg k)(A.lane_store view)=[::false] ->
 Store.acc(B.reg k)(C.next_registers(V.view_state view))=[::false].
Proof.
 move=>SATP Current. have NextZero:=L.next_payload_zero view k SATP Current.
 have[word[Value Saved]]:=A.lane_driver_value view(B.reg k)1(B.clock k)(B.decl_prefix k)(B.decl_suffix k)(B.drive_prefix k)(B.drive_suffix k)(B.driver k)(B.decl_split k)(B.drive_split k)(B.is_reg k)(B.decl_before k)(B.decl_after k)(B.drive_after k).
 rewrite(F.invalid_free_value(B.driver k)choices phase[::](F.ConnectionBody(B.reg k))(A.lane_store view)(V.view_types view)ltac:(destruct k;reflexivity))in Value.
 injection Value as Same. rewrite -Same in Saved.
 have Zero:is_zero(C.value(B.driver k)(A.lane_store view)(V.view_types view))=true.
 { unfold B.driver. rewrite Fit.value_mux Fit.value_ref Fit.value_literal. cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp(B.next_node k)(V.view_types view));case:(is_zero(Store.acc(B.reset k)(A.lane_store view)));try reflexivity;
   first[exact(W.zero_zext _ _ NextZero)|exact(W.zero_sext _ _ NextZero)|apply W.zero_zext;reflexivity|apply W.zero_sext;reflexivity]. }
 have Fitted:=W.zero_fit(Fuint 1)_ Zero.
 have Width:size(C.fit(Fuint 1)(C.value(B.driver k)(A.lane_store view)(V.view_types view)))= 1 by rewrite Fit.fit_uint_low size_low.
 have Result:=is_zero_zeros Fitted. rewrite Width in Result. exact(Logic.eq_trans Saved Result).
Qed.
Theorem actual_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->forall k,Store.acc(B.reg k)(A.lane_store(P.actual choices current))=[::false].
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k. exact(first_zero choices reset_inputs initial(F.Cycle 0)inputs states view k Init).
 - have SATP:=DUTSoftwareCSRIMStrictRun.DUTSoftwareCSRIMStrictRun.actual_zero choices reset_sample initial whole Initialize Domain before records Past DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[P.point_of P.actual]in SATP,IH|-*. move=>k.
   have Carry:=A.lane_current_carry v1(B.reg k)1(B.clock k)(B.decl_prefix k)(B.decl_suffix k)(V.view_state v0)(V.view_root v0)(B.decl_split k)(B.decl_after k)(B.pending_frame k).
   rewrite Carry. exact(next_zero v0 k SATP(IH k)).
Qed.
Theorem actual_vm_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->forall k,is_zero(Store.acc(L.vm k)(A.lane_store(P.actual choices current)))=true.
Proof.
 move=>Init Domain current records Execution k. have SATP:=DUTSoftwareCSRIMStrictRun.DUTSoftwareCSRIMStrictRun.actual_zero choices reset_sample initial whole Init Domain current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp.
 exact(proj2(L.vm_zero(P.actual choices current)k SATP)).
Qed.
End BareTLBValidStrictRun.
Print Assumptions BareTLBValidStrictRun.actual_zero.
Print Assumptions BareTLBValidStrictRun.actual_vm_zero.
