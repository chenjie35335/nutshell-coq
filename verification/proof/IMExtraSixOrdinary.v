From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFValidOrdinary IBFExtraEffectiveOffset IBFOffsetSixValidByLength IBFIdleOddNoValid ReferenceImmediateMuxSemantics.
Module IMExtraSixOrdinary.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem actual_ordinary choices initial whole current records:
 S.execution choices initial whole current records ->D.domain choices initial whole ->
 Store.acc 51294%num(A.lane_store(P.actual choices current))=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store(P.actual choices current))=from_nat 3 6 ->
 Store.acc 46570%num(A.lane_store(P.actual choices current))=[::true] ->
 Store.acc 46488%num(A.lane_store(P.actual choices current))=[::false] ->
 is_zero(Store.acc 1343%num(A.lane_store(P.actual choices current)))=true ->
 Store.acc 51324%num(A.lane_store(P.actual choices current))=[::false] /\
 Store.acc 46226%num(A.lane_store(P.actual choices current))=[::false].
Proof.
 move=>Execution Domain State Offset Input Mask Reset.
 have Effective:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.effective_six(P.actual choices current)State Offset.
 have[OrdinaryType[word[Value Sink]]]:=M.equation(P.actual choices current)(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true).
 change(TE.vtyp 51324%num(V.view_types(P.actual choices current))=Fuint 1)in OrdinaryType.
 have Width:size(Store.acc 51324%num(A.lane_store(P.actual choices current)))= 1.
 { rewrite Sink. cbn[LoFirrtl.type_of_fexpr]. by rewrite Fit.fit_uint_low size_low. }
 have[compressed CompWord]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ Width.
 have Valid:=IBFOffsetSixValidByLength.IBFOffsetSixValidByLength.actual_valid(P.actual choices current)true compressed State Effective CompWord Mask.
 rewrite Input /= in Valid.
 destruct compressed.
 - have Ordinary:=IMCFValidOrdinary.IMCFValidOrdinary.actual_ordinary choices initial whole current records Execution Domain Reset Valid.
   rewrite CompWord in Ordinary. discriminate Ordinary.
 - exact(conj CompWord Valid).
Qed.
Print Assumptions actual_ordinary.
End IMExtraSixOrdinary.
