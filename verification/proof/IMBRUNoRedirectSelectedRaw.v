From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMBRUNoRedirectCapturePrediction IMNoExceptionSelectedPCEXFU JALRecordedFunctionModes JALRRecordedFunctionModes EXNormalALUValid IMPCReceiptJumpSelection IMNoExceptionSelectedBranchFU BranchThreeViewFunction BranchThreeViewInstruction. 
Module IMBRUNoRedirectSelectedRaw.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module FU:=IMNoExceptionSelectedPCEXFU.IMNoExceptionSelectedPCEXFU.
Module I:=IMPCArithmeticCapture.IMPCArithmeticCapture.
Module Select:=IMPCReceiptJumpSelection.IMPCReceiptJumpSelection.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module Bridge:=IMBRUNoRedirectCapturePrediction.IMBRUNoRedirectCapturePrediction.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem jump_three_views choices inputs initial current records owner wbinputs wbstates refinputs refstates direct
 (wb:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)wbinputs wbstates)
 (reference:V.edge_view choices(F.Cycle(P.cycle choices current).+2)wbstates refinputs refstates):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)current records ->
 T.ex_token(P.tokens choices current)=Some owner ->
 T.active(A.lane_store wb)7921%num=true ->Store.acc 46584%num(A.lane_store wb)=[::false] ->
 is_zero(Store.acc 9772%num(A.lane_store reference))=false ->
 is_zero(Store.acc(Select.guard direct)(A.lane_store reference))=false ->
 Store.acc 46586%num(A.lane_store wb)=low 39(Store.acc 7674%num(A.lane_store(P.actual choices current))).
Proof.
 move=>Init Domain Past Slot Active NoRedirect Checker Selected.
 have History:=@O.actual_origin choices inputs initial current records Past.
 have[Reset[Flush Consume]]:=@O.selected_gates choices current wbinputs wbstates refinputs refstates wb reference Checker.
 have Unit:Store.acc 7967%num(A.lane_store(P.actual choices current))=from_nat 3 0.
 { destruct direct.
 - exact(@FU.selected_ex_fu choices inputs initial current records Past Init Domain wbinputs wbstates refinputs refstates wb reference owner I.OpJAL Slot Selected).
 - exact(@FU.selected_ex_fu choices inputs initial current records Past Init Domain wbinputs wbstates refinputs refstates wb reference owner I.OpJALR Slot Selected). }
 have Valid:=EXNormalALUValid.EXNormalALUValid.actual_owner_valid choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)(P.previous choices current)(P.inputs choices current)(P.actual choices current)owner History Slot Flush Unit.
 have[code[Code Function]]:exists code,List.In code [::88;90;92;94] /\Store.acc 41617%num(A.lane_store(P.actual choices current))=from_nat 7 code.
 { destruct direct.
 - have[f Function]:=JALRecordedFunctionModes.JALRecordedFunctionModes.selected_three_view_function choices _ _ _ _ _ _ _ _ _ _ (P.actual choices current)wb reference owner History Slot Unit Selected.
   exists(JALActualResolvedTarget.JALActualResolvedTarget.code f). split;last exact Function. destruct f;cbn[JALActualResolvedTarget.JALActualResolvedTarget.code List.In];tauto.
 - have[f Function]:=JALRRecordedFunctionModes.JALRRecordedFunctionModes.selected_three_view_function choices _ _ _ _ _ _ _ _ _ _ (P.actual choices current)wb reference owner History Slot Unit Selected.
   exists(JALRActualResolvedTarget.JALRActualResolvedTarget.code f). split;last exact Function. destruct f;cbn[JALRActualResolvedTarget.JALRActualResolvedTarget.code List.In];tauto. }
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (P.actual choices current)wb Consume Active NoRedirect.
 have Match:=IMJumpNoRedirectPrediction.IMJumpNoRedirectPrediction.no_redirect_prediction(P.actual choices current)code Code Function Valid NoALU.
 by rewrite Target Match ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)).
Qed.
Theorem branch_three_views choices inputs initial current records owner wbinputs wbstates refinputs refstates n
 (wb:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)wbinputs wbstates)
 (reference:V.edge_view choices(F.Cycle(P.cycle choices current).+2)wbstates refinputs refstates):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)current records ->
 T.ex_token(P.tokens choices current)=Some owner ->
 T.active(A.lane_store wb)7921%num=true ->Store.acc 46584%num(A.lane_store wb)=[::false] ->
 is_zero(Store.acc 9772%num(A.lane_store reference))=false ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::](P.states choices current)wbinputs false=Some wbstates ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+2)1[::lo_module_0]0%num[::]wbstates refinputs false=Some refstates ->
 n<6 ->is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(A.lane_store reference))=false ->
 Store.acc 46586%num(A.lane_store wb)=low 39(Store.acc 7674%num(A.lane_store(P.actual choices current))).
Proof.
 move=>Init Domain Past Slot Active NoRedirect Checker EvalWB EvalRef Bound Selected.
 have History:=@O.actual_origin choices inputs initial current records Past.
 have[Reset[Flush Consume]]:=@O.selected_gates choices current wbinputs wbstates refinputs refstates wb reference Checker.
 have Unit:=@IMNoExceptionSelectedBranchFU.IMNoExceptionSelectedBranchFU.selected_ex_fu choices inputs initial current records Past Init Domain wbinputs wbstates refinputs refstates wb reference owner n Bound Slot Selected.
 have Valid:=EXNormalALUValid.EXNormalALUValid.actual_owner_valid choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)(P.previous choices current)(P.inputs choices current)(P.actual choices current)owner History Slot Flush Unit.
 have Function:=BranchThreeViewFunction.BranchThreeViewFunction.actual_function choices _ _ _ _ _ _ _ _ _ _ (P.actual choices current)wb reference owner n Bound History EvalWB EvalRef Slot Unit Selected.
 have Ordinary:=BranchThreeViewInstruction.BranchThreeViewInstruction.actual_instruction_low2 choices _ _ _ _ _ _ _ _ _ _ (P.actual choices current)wb reference owner n Bound History EvalWB EvalRef Slot Selected.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)History owner Slot.
 have Sources:=Bridge.actual_sources _ _ _ _ _ Past.
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (P.actual choices current)wb Consume Active NoRedirect.
 have Match:=EXIMBranchNoRedirectPrediction.EXIMBranchNoRedirectPrediction.actual_prediction_matches_resolved choices _ initial(Prefix.samples inputs)(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)owner issue(P.actual choices current)n Init(proj1 Domain)History Sources Slot At Bound Function Ordinary Valid NoALU.
 by rewrite Target Match.
Qed.
End IMBRUNoRedirectSelectedRaw.
