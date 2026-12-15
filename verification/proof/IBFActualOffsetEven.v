From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFOffsetEvenControl IBFExtraTwoInverseStep IBFOffsetReachableShape IBFOffsetTwoActualReady.
Module IBFActualOffsetEven.












Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma lsb_fit3 word:lsb(LoCircuit.LoCircuit.fit(Fuint 3)word)=lsb word.
Proof. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. by destruct word. Qed.
Theorem actual_next_even choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->lsb(Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 lsb(Store.acc 51292%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))=false.
Proof.
 move=>Run OldEven.
 have[o0[o1[o2 Old]]]:=IBFOffsetReachableShape.IBFOffsetReachableShape.actual_shape choices initial whole current records Run.
 rewrite Old /= in OldEven. destruct o0;first discriminate OldEven.
 have ET:=DUTIBFAlignedWords.DUTIBFAlignedWords.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto).
 have EW:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.node_size(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51406%num _(75,115)3 Logic.eq_refl Logic.eq_refl ET.
 have[e0[e1[e2 Effective]]]:=IBFOffsetTwoActualReady.IBFOffsetTwoActualReady.shape_three _ EW.
 have[RT _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 51324%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=Fuint 1)in RT.
 have[r RVC]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ (IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.node_size(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51324%num _(76,7)1 Logic.eq_refl Logic.eq_refl RT).
 have Branch:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)46500%num 46499%num 4 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have BW:size(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=4 by rewrite Branch ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BW.
 have T0:=IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.actual_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51440%num(Fuint 1)ltac:(cbn[IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.fields List.In];tauto).
 have T1:=IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.actual_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51408%num(Fuint 1)ltac:(cbn[IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.fields List.In];tauto).
 have[f0 Fire0]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ (IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.node_size(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51440%num _(76,113)1 Logic.eq_refl Logic.eq_refl T0).
 have[f1 Fire1]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ (IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.node_size(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51408%num _(77,28)1 Logic.eq_refl Logic.eq_refl T1).
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(IBFOffsetEvenControl.IBFOffsetEvenControl.frontier e0 e1 e2 r b0 b1 b2 b3 f0 f1 o1 o2).
 { unfold IBFOffsetEvenControl.IBFOffsetEvenControl.frontier. constructor;first exact(conj ET Effective). constructor;first exact(conj RT RVC).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)46500%num(Fuint 4)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))BranchWord).
   constructor;first exact(conj T0 Fire0). constructor;first exact(conj T1 Fire1).
   constructor;first exact(conj(DUTIBFInputTypes.DUTIBFInputTypes.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto))Old). constructor. }
 have[E0 E1]:=IBFOffsetEvenControl.IBFOffsetEvenControl.actual_even(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)e0 e1 e2 r b0 b1 b2 b3 f0 f1 o1 o2 Front.
 have Control:lsb(Store.acc 51291%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false.
 { rewrite(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51291(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51338(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51352(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51367(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51377(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
   repeat match goal with |-context[is_zero ?v]=>case:(is_zero v)end;
   rewrite !lsb_fit3;try exact E0;try exact E1;try reflexivity;try by rewrite Old. }
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_suffix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_reg_member IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_before IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51292%num)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))Logic.eq_refl)in Value.
 unfold IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body in Value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.actual_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)51291%num(Fuint 3)ltac:(cbn[IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.fields List.In];tauto))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case Reset:(is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))in Value.
 - change(Some(Store.acc 51291%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=Some word)in Value.
   injection Value as Same. by rewrite Next -Same lsb_fit3.
 - change(Some(from_nat 3 0)=Some word)in Value. injection Value as Same. by rewrite Next -Same.
Qed.
Theorem actual_even choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->lsb(Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false.
Proof.
 move=>Run. induction Run as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Run IH Link Eval].
 - have[root[Root[_ Zero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts 51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix Logic.eq_refl IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_pending_frame Init.
   change(lsb(Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false).
   by rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix root Root IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_pending_frame)Zero.
 - have Next:=actual_next_even choices initial whole before records Run IH.
   destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
   change(lsb(Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=false).
   by rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_pending_frame).
Qed.
Print Assumptions actual_even.
End IBFActualOffsetEven.
