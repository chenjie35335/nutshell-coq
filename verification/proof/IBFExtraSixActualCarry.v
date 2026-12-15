From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFExtraSixCarryStep IBFExtraEffectiveOffset IBFIdleOddNoValid DUTIBFInputTypes DUTIBFAlignedWords DUTIBFControlFields DUTIBFIdleSelection DUTIBFStateInitialization ReferenceImmediateMuxSemantics.
Module IBFExtraSixActualCarry.












Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_step choices initial whole before after:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 3 6 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=true /\
 Store.acc 51288%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) /\
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=
 from_nat 2(if nth false(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))2 then 3 else 2).
Proof.
 move=>Link State Offset Ordinary Input Mask Reset.
 have Effective:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.effective_six(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Offset.
 have Branch:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46500%num 46499%num 4 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have BW:size(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))= 4 by rewrite Branch ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BW.
 have OutReady:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46490%num 46489%num 1 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have RW:size(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))= 1 by rewrite OutReady ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ready ReadyWord]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ RW.
 have OutValid:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46226%num 51301%num 1 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have VW:size(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))= 1 by rewrite OutValid ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ov ValidWord]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ VW.
 have[OrdinaryType _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true).
 change(TE.vtyp 51324%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=Fuint 1)in OrdinaryType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(IBFExtraSixCarryStep.IBFExtraSixCarryStep.frontier b0 b1 b2 b3 ov ready).
 { unfold IBFExtraSixCarryStep.IBFExtraSixCarryStep.frontier.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))State).
   constructor;first exact(conj(DUTIBFInputTypes.DUTIBFInputTypes.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto))Offset).
   constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Effective).
   constructor;first exact(conj OrdinaryType Ordinary).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46500%num(Fuint 4)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))BranchWord).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46570%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Input).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46226%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))ValidWord).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46490%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))ReadyWord).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Mask).
   constructor. }
 have[Overwrite _]:=IBFExtraSixCarryStep.IBFExtraSixCarryStep.actual_controls(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)b0 b1 b2 b3 ov ready Front.
 have[Saved NextState]:=IBFExtraSixCarryStep.IBFExtraSixCarryStep.actual_next(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)b0 b1 b2 b3 ov ready Front Reset.
 split;first exact Overwrite. rewrite BranchWord /=.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 split.
 - rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 51288%num 39 46572%num IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_prefix IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_split IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_after IBFCarryPCBindings.IBFCarryPCBindings.pc_pending_frame).
   exact Saved.
 - rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame).
   exact NextState.
Qed.
Print Assumptions actual_step.
End IBFExtraSixActualCarry.
