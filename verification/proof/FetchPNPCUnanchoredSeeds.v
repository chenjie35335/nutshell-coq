From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchPNPCActualUpdateHistory FetchSequentialPCBindings FetchPCResetStallStep RFInitializationBase EXMemoryReportExecutionAncestorFacts.
Module FetchPNPCUnanchoredSeeds.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module H:=FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.
Module B:=FetchSequentialPCBindings.FetchSequentialPCBindings.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition reset_pc:=C.fit(Fuint 39)(zext 7(zeros 31++[::true])).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma first_pc choices initial whole current records:
 S.execution choices initial whole current records ->P.cycle choices current= 0 ->
 low 39(Store.acc 51583%num(A.lane_store(P.actual choices current)))=zeros 39.
Proof.
 move=>Execution Zero. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past Link Eval].
 - cbn[P.actual P.point_of].
   have[root[Root[_ Fetch]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts 51583%num 39 46595%num B.pc_decl_prefix B.pc_decl_suffix Logic.eq_refl B.pc_decl_split B.pc_decl_after B.pc_pending_frame Init.
   have Carry:=A.lane_current_carry view 51583%num 39 46595%num B.pc_decl_prefix B.pc_decl_suffix root Root B.pc_decl_split B.pc_decl_after B.pc_pending_frame.
   by rewrite Carry Fetch ?low_zeros.
 - rewrite(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after Link)in Zero. discriminate Zero.
Qed.
Theorem history_none_seed choices initial whole current last:
 H.history choices initial whole current last ->last=None ->
 low 39(Store.acc 51583%num(A.lane_store(P.actual choices current)))=zeros 39 \/
 low 39(Store.acc 51583%num(A.lane_store(P.actual choices current)))=reset_pc.
Proof.
 move=>History. induction History as[current records Execution Cycle|before after old History IH Link].
 - move=>_. left. exact(first_pc choices initial whole current records Execution Cycle).
 - destruct Link as[k older i0 s0 i1 s1 tok stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[P.cycle P.actual P.point_of]in IH|-*. unfold H.advance.
   case Reset:(is_zero(Store.acc 46594%num(A.lane_store v0))).
   + case Update:(is_zero(Store.acc 51626%num(A.lane_store v0)));last by intros;discriminate.
     move=>At. rewrite(FetchPCResetStallStep.FetchPCResetStallStep.stalled choices _ _ _ _ _ _ _ v0 v1 Reset Update).
     exact(IH At).
   + move=>_. right. rewrite(FetchPCResetStallStep.FetchPCResetStallStep.two_views choices _ _ _ _ _ _ _ v0 v1)Reset.
     by rewrite/reset_pc !Fit.fit_uint_low(low_low _(leqnn 39)).
Qed.
Print Assumptions history_none_seed.
End FetchPNPCUnanchoredSeeds.
