From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFExtraSixCarryStep IBFExtraEffectiveOffset IBFIdleOddNoValid DUTIBFInputTypes DUTIBFAlignedWords DUTIBFControlFields DUTIBFIdleSelection DUTIBFStateInitialization ReferenceImmediateMuxSemantics.
Module IBFExtraSixActualCarry.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Module D:=IBFExtraSixCarryStep.IBFExtraSixCarryStep.
Module Shape:=IBFIdleOddNoValid.IBFIdleOddNoValid.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module C:=LoCircuit.LoCircuit.
Module O:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.
Module PC:=IBFCarryPCBindings.IBFCarryPCBindings.
Module ST:=DUTIBFStateBindings.DUTIBFStateBindings.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem actual_step choices initial whole before after:
 E.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(A.lane_store(E.actual choices before))=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store(E.actual choices before))=from_nat 3 6 ->
 Store.acc 51324%num(A.lane_store(E.actual choices before))=[::false] ->
 Store.acc 46570%num(A.lane_store(E.actual choices before))=[::true] ->
 Store.acc 46488%num(A.lane_store(E.actual choices before))=[::false] ->
 is_zero(Store.acc 46571%num(A.lane_store(E.actual choices before)))=true ->
 O.overwrite(A.lane_store(E.actual choices before))=true /\
 Store.acc 51288%num(A.lane_store(E.actual choices after))=C.fit(Fuint 39)(Store.acc 51299%num(A.lane_store(E.actual choices before))) /\
 Store.acc 51294%num(A.lane_store(E.actual choices after))=
 from_nat 2(if nth false(Store.acc 46500%num(A.lane_store(E.actual choices before)))2 then 3 else 2).
Proof.
 move=>Link State Offset Ordinary Input Mask Reset.
 have Effective:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.effective_six(E.actual choices before)State Offset.
 have Branch:=A.lane_reference_connection(E.actual choices before)46500%num 46499%num 4 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have BW:size(Store.acc 46500%num(A.lane_store(E.actual choices before)))= 4 by rewrite Branch P.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=Shape.shape_four _ BW.
 have OutReady:=A.lane_reference_connection(E.actual choices before)46490%num 46489%num 1 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have RW:size(Store.acc 46490%num(A.lane_store(E.actual choices before)))= 1 by rewrite OutReady P.fit_uint_low size_low.
 have[ready ReadyWord]:=Shape.shape_one _ RW.
 have OutValid:=A.lane_reference_connection(E.actual choices before)46226%num 51301%num 1 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have VW:size(Store.acc 46226%num(A.lane_store(E.actual choices before)))= 1 by rewrite OutValid P.fit_uint_low size_low.
 have[ov ValidWord]:=Shape.shape_one _ VW.
 have[OrdinaryType _]:=M.equation(E.actual choices before)(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true).
 change(TE.vtyp 51324%num(V.view_types(E.actual choices before))=Fuint 1)in OrdinaryType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types(E.actual choices before))(A.lane_store(E.actual choices before))(D.frontier b0 b1 b2 b3 ov ready).
 { unfold D.frontier.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type(E.actual choices before))State).
   constructor;first exact(conj(DUTIBFInputTypes.DUTIBFInputTypes.field_type(E.actual choices before)51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto))Offset).
   constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type(E.actual choices before)51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Effective).
   constructor;first exact(conj OrdinaryType Ordinary).
   constructor;first exact(conj(B.field_type(E.actual choices before)46500%num(Fuint 4)ltac:(cbn[B.typed_fields List.In];tauto))BranchWord).
   constructor;first exact(conj(B.field_type(E.actual choices before)46570%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Input).
   constructor;first exact(conj(B.field_type(E.actual choices before)46226%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))ValidWord).
   constructor;first exact(conj(B.field_type(E.actual choices before)46490%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))ReadyWord).
   constructor;first exact(conj(B.field_type(E.actual choices before)46488%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Mask).
   constructor. }
 have[Overwrite _]:=D.actual_controls(E.actual choices before)b0 b1 b2 b3 ov ready Front.
 have[Saved NextState]:=D.actual_next(E.actual choices before)b0 b1 b2 b3 ov ready Front Reset.
 split;first exact Overwrite. rewrite BranchWord /=.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 split.
 - rewrite(A.lane_current_carry v1 51288%num 39 46572%num PC.pc_decl_prefix PC.pc_decl_suffix(V.view_state v0)(V.view_root v0)PC.pc_decl_split PC.pc_decl_after PC.pc_pending_frame).
   exact Saved.
 - rewrite(A.lane_current_carry v1 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix(V.view_state v0)(V.view_root v0)ST.state_decl_split ST.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame).
   exact NextState.
Qed.
Print Assumptions actual_step.
End IBFExtraSixActualCarry.
