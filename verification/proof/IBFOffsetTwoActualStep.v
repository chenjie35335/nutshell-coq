From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFOffsetReachableShape IBFExtraOffsetRegisterStep IBFIdleOddNoValid DUTIBFInputTypes DUTIBFAlignedWords DUTIBFControlFields DUTIBFIdleSelection ReferenceImmediateMuxSemantics.
Module IBFOffsetTwoActualStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Module D:=IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.
Module Shape:=IBFIdleOddNoValid.IBFIdleOddNoValid.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem actual_step choices initial whole before after records extra:
 S.execution choices initial whole before records ->
 E.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(A.lane_store(E.actual choices before))=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(A.lane_store(E.actual choices before))=from_nat 3 2 ->
 Store.acc 51324%num(A.lane_store(E.actual choices before))=[::false] ->
 nth false(Store.acc 46500%num(A.lane_store(E.actual choices before)))1=false ->
 Store.acc 46226%num(A.lane_store(E.actual choices before))=[::true] ->
 Store.acc 46490%num(A.lane_store(E.actual choices before))=[::true] ->
 Store.acc 46488%num(A.lane_store(E.actual choices before))=[::false] ->
 is_zero(Store.acc 46571%num(A.lane_store(E.actual choices before)))=true ->
 Store.acc 51292%num(A.lane_store(E.actual choices after))=from_nat 3 6 /\
 Store.acc 51294%num(A.lane_store(E.actual choices after))=from_nat 2 1.
Proof.
 move=>Execution Link State Offset Ordinary Second OutValid OutReady Mask Reset.
 have[o0[o1[o2 OldOffset]]]:=IBFOffsetReachableShape.IBFOffsetReachableShape.actual_shape choices initial whole before records Execution.
 have Branch:=A.lane_reference_connection(E.actual choices before)46500%num 46499%num 4 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have BW:size(Store.acc 46500%num(A.lane_store(E.actual choices before)))= 4 by rewrite Branch P.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=Shape.shape_four _ BW.
 rewrite BranchWord /= in Second. subst b1.
 have Input:=A.lane_reference_connection(E.actual choices before)46570%num 46569%num 1 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have IW:size(Store.acc 46570%num(A.lane_store(E.actual choices before)))= 1 by rewrite Input P.fit_uint_low size_low.
 have[iv InputWord]:=Shape.shape_one _ IW.
 have[OrdinaryType _]:=M.equation(E.actual choices before)(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true).
 change(TE.vtyp 51324%num(V.view_types(E.actual choices before))=Fuint 1)in OrdinaryType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types(E.actual choices before))(A.lane_store(E.actual choices before))(D.frontier extra b0 b2 b3 iv o0 o1 o2).
 { unfold D.frontier.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type(E.actual choices before))State).
   constructor;first exact(conj(DUTIBFInputTypes.DUTIBFInputTypes.field_type(E.actual choices before)51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto))OldOffset).
   constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type(E.actual choices before)51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Offset).
   constructor;first exact(conj OrdinaryType Ordinary).
   constructor;first exact(conj(B.field_type(E.actual choices before)46500%num(Fuint 4)ltac:(cbn[B.typed_fields List.In];tauto))BranchWord).
   constructor;first exact(conj(B.field_type(E.actual choices before)46570%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))InputWord).
   constructor;first exact(conj(B.field_type(E.actual choices before)46226%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))OutValid).
   constructor;first exact(conj(B.field_type(E.actual choices before)46490%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))OutReady).
   constructor;first exact(conj(B.field_type(E.actual choices before)46488%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Mask).
   constructor. }
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 exact(IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.actual_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 extra b0 b2 b3 iv o0 o1 o2 Front Reset).
Qed.
Print Assumptions actual_step.
End IBFOffsetTwoActualStep.
