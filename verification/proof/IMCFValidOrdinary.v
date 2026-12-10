From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendCFConsumeOrder FrontendIMInstructionDomain IBFCapturedIMWord IBFHalfwordPCContract DUTFrontendPipelineBits DUTFrontendPipelineFields DUTFrontendAssumeResetControlView IMNoExceptionActualPoint.
Module IMCFValidOrdinary.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module F:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.
Module H:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module R:=DUTFrontendAssumeResetControl.DUTFrontendAssumeResetControl.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem reset_gate choices initial whole current records:
 S.execution choices initial whole current records ->
 is_zero(Store.acc 1343%num(A.lane_store(P.actual choices current)))=true ->
 Store.acc 46225%num(A.lane_store(P.actual choices current))=[::true].
Proof.
 move=>Execution Reset.
 have[entry[last Flow]]:=F.actual_prefix choices initial whole current records Execution.
 have[History _]:=F.flow_facts choices initial whole current entry last Flow.
 have[Old _]:=H.history_correspondence choices(P.cycle choices current)(P.states choices current)entry History(V.view_state(P.actual choices current))(V.view_root(P.actual choices current)).
 have[iv[ready[consume[flush[reset[Front ResetWord]]]]]]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.actual_frontier(P.actual choices current)(H.occupied entry)Old.
 rewrite ResetWord in Reset. destruct reset;first discriminate Reset.
 have Typ:=DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type(P.actual choices current)1343%num(Fuint 1)ltac:(cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 have ResetFront:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types(P.actual choices current))(A.lane_store(P.actual choices current))(R.frontier false).
 { constructor;first exact(conj Typ ResetWord). constructor. }
 exact(proj2(R.control_value choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices current))[::] _ _ false 46225%num(Fuint 1)[::true]ResetFront(DUTFrontendAssumeResetControlView.DUTFrontendAssumeResetControlView.actual_equations _ _ _ _ _(P.actual choices current))ltac:(cbn[R.targets List.In];tauto))).
Qed.
(* The IM boundary constrains valid&&!reset, even while not ready.
   No capture/outputfire premise is used here. *)
Theorem actual_ordinary choices initial whole current records:
 S.execution choices initial whole current records ->D.domain choices initial whole ->
 is_zero(Store.acc 1343%num(A.lane_store(P.actual choices current)))=true ->
 Store.acc 46226%num(A.lane_store(P.actual choices current))=[::true] ->
 Store.acc 51324%num(A.lane_store(P.actual choices current))=[::false].
Proof.
 move=>Execution Domain Reset Valid.
 have Gate:=reset_gate choices initial whole current records Execution Reset.
 have Reach:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole current records Execution.
 have IM:=Domain(P.cycle choices current)(A.lane_store(P.actual choices current))Reach(conj Valid Gate).
 have Low:=IBFCapturedIMWord.IBFCapturedIMWord.im_word_low_two _ IM.
 rewrite(IBFCapturedIMWord.IBFCapturedIMWord.output_low_two(P.actual choices current))in Low.
 by rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.actual_compressed(P.actual choices current))/IBFHalfwordPCContract.IBFHalfwordPCContract.compressed IBFCapturedIMWord.IBFCapturedIMWord.extract_zero Low eqxx.
Qed.
Print Assumptions actual_ordinary.
End IMCFValidOrdinary.
