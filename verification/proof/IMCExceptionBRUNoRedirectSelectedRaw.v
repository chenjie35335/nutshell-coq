From NutProof Require IMCExceptionOrdinaryPCReceiptOrdinaryJumpSelection IMCExceptionOrdinarySelectedBranchFU IMCExceptionOrdinarySelectedControlEXFU IMCExceptionOrdinarySelectedPCEXFU.
From NutProof Require FrontendIMCLegalInstructionDomain.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CBRecordedFunction CBranchSourceFields CControlReferencePatterns CJRecordedFunctionModes CRegisterJumpRecordedFunctionModes EXIMCBranchNoRedirectPrediction IMCBRUNoRedirectCapturePrediction JALRecordedFunctionModes JALRRecordedFunctionModes EXNormalALUValid BranchThreeViewFunction BranchThreeViewInstruction. 
Module IMCExceptionBRUNoRedirectSelectedRaw.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem jump_three_views choices inputs initial current records owner wbinputs wbstates refinputs refstates direct
 (wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)wbinputs wbstates)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+2)wbstates refinputs refstates):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 (FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\ is_zero(Store.acc 42680%num (ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(ActualRegisterLane.ActualRegisterLane.lane_store wb)7921%num=true ->Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=[::false] ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 is_zero(Store.acc(IMCExceptionOrdinaryPCReceiptOrdinaryJumpSelection.IMCExceptionOrdinaryPCReceiptOrdinaryJumpSelection.guard direct)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 39(Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
Proof.
 move=>Init Domain Past Slot Active NoRedirect Checker Selected.
 have History:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Past.
 have[Reset[Flush Consume]]:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.selected_gates choices current wbinputs wbstates refinputs refstates wb reference Checker.
 have Unit:Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 3 0.
 { destruct direct.
 - exact(@IMCExceptionOrdinarySelectedPCEXFU.IMCExceptionOrdinarySelectedPCEXFU.selected_ex_fu choices inputs initial current records Past Init Domain wbinputs wbstates refinputs refstates wb reference owner IMPCArithmeticCapture.IMPCArithmeticCapture.OpJAL Slot Selected).
 - exact(@IMCExceptionOrdinarySelectedPCEXFU.IMCExceptionOrdinarySelectedPCEXFU.selected_ex_fu choices inputs initial current records Past Init Domain wbinputs wbstates refinputs refstates wb reference owner IMPCArithmeticCapture.IMPCArithmeticCapture.OpJALR Slot Selected). }
 have Valid:=EXNormalALUValid.EXNormalALUValid.actual_owner_valid choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner History Slot Flush Unit.
 have[code[Code Function]]:exists code,List.In code [::88;90;92;94] /\Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 7 code.
 { destruct direct.
 - have[f Function]:=JALRecordedFunctionModes.JALRecordedFunctionModes.selected_three_view_function choices _ _ _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb reference owner History Slot Unit Selected.
   exists(JALActualResolvedTarget.JALActualResolvedTarget.code f). split;last exact Function. destruct f;cbn[JALActualResolvedTarget.JALActualResolvedTarget.code List.In];tauto.
 - have[f Function]:=JALRRecordedFunctionModes.JALRRecordedFunctionModes.selected_three_view_function choices _ _ _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb reference owner History Slot Unit Selected.
   exists(JALRActualResolvedTarget.JALRActualResolvedTarget.code f). split;last exact Function. destruct f;cbn[JALRActualResolvedTarget.JALRActualResolvedTarget.code List.In];tauto. }
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb Consume Active NoRedirect.
 have Match:=IMJumpNoRedirectPrediction.IMJumpNoRedirectPrediction.no_redirect_prediction(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)code Code Function Valid NoALU.
 by rewrite Target Match ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)).
Qed.
Theorem branch_three_views choices inputs initial current records owner issue source fid wbinputs wbstates refinputs refstates n
 (wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)wbinputs wbstates)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+2)wbstates refinputs refstates):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 (FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\ is_zero(Store.acc 42680%num (ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices fid source ->
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num source) ->
 Store.acc 8140%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num source) ->
 Store.acc 8108%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num source) ->
 IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num source)=false ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(ActualRegisterLane.ActualRegisterLane.lane_store wb)7921%num=true ->Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=[::false] ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)wbinputs false=Some wbstates ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+2)1[::lo_module_0]0%num[::]wbstates refinputs false=Some refstates ->
 n<6 ->is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 39(Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
Proof.
 move=>Init Domain Past Slot At Capture PC Prediction Index Uncompressed Active NoRedirect Checker EvalWB EvalRef Bound Selected.
 have History:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Past.
 have[Reset[Flush Consume]]:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.selected_gates choices current wbinputs wbstates refinputs refstates wb reference Checker.
 have Unit:=@IMCExceptionOrdinarySelectedBranchFU.IMCExceptionOrdinarySelectedBranchFU.selected_ex_fu choices inputs initial current records Past Init Domain wbinputs wbstates refinputs refstates wb reference owner n Bound Slot Selected.
 have Valid:=EXNormalALUValid.EXNormalALUValid.actual_owner_valid choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner History Slot Flush Unit.
 have Function:=BranchThreeViewFunction.BranchThreeViewFunction.actual_function choices _ _ _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb reference owner n Bound History EvalWB EvalRef Slot Unit Selected.
 have Ordinary:=BranchThreeViewInstruction.BranchThreeViewInstruction.actual_instruction_low2 choices _ _ _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb reference owner n Bound History EvalWB EvalRef Slot Selected.
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb Consume Active NoRedirect.
 have Encoding:extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=
 (if IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num source)then[::true;false]else[::true;true]).
 { by rewrite Uncompressed. }
 have Match:=EXIMCBranchNoRedirectPrediction.EXIMCBranchNoRedirectPrediction.actual_prediction_matches_resolved choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)owner issue source fid(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)n History Slot At Capture PC Prediction Index Bound Function Encoding Valid NoALU.
 by rewrite Target Match.
Qed.
Theorem compressed_jump_three_views choices inputs initial current records owner wbinputs wbstates refinputs refstates op
 (wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)wbinputs wbstates)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+2)wbstates refinputs refstates):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 (FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\ is_zero(Store.acc 42680%num (ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(ActualRegisterLane.ActualRegisterLane.lane_store wb)7921%num=true ->Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=[::false] ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 (op=CControlCaptureDecode.CControlCaptureDecode.O.CJ \/ op=CControlCaptureDecode.CControlCaptureDecode.O.CJR \/ op=CControlCaptureDecode.CControlCaptureDecode.O.CJALR) ->
 is_zero(Store.acc(IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 39(Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
Proof.
 move=>Init Domain Past Slot Active NoRedirect Checker Cases Selected.
 have History:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Past.
 have[Reset[Flush Consume]]:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.selected_gates choices current wbinputs wbstates refinputs refstates wb reference Checker.
 have Unit:=@IMCExceptionOrdinarySelectedControlEXFU.IMCExceptionOrdinarySelectedControlEXFU.selected_ex_fu choices inputs initial current records Past Init Domain wbinputs wbstates refinputs refstates wb reference owner op Slot Selected.
 have Valid:=EXNormalALUValid.EXNormalALUValid.actual_owner_valid choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner History Slot Flush Unit.
 have Pattern:=CControlReferencePatterns.CControlReferencePatterns.three_view_pattern choices _ _ _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb reference op Selected.
 have[code[Code Function]]:exists code,List.In code[::88;90;92;94] /\Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 7 code.
 { destruct Cases as[Direct|Register].
 - subst op. have[f Function]:=CJRecordedFunctionModes.CJRecordedFunctionModes.same_owner_ex_function choices _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner History Slot Pattern Unit.
   exists(JALActualResolvedTarget.JALActualResolvedTarget.code f). split;last exact Function. destruct f;cbn[JALActualResolvedTarget.JALActualResolvedTarget.code List.In];tauto.
 - have[f Function]:=CRegisterJumpRecordedFunctionModes.CRegisterJumpRecordedFunctionModes.same_owner_ex_function choices _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner op Register History Slot Pattern Unit.
   exists(JALRActualResolvedTarget.JALRActualResolvedTarget.code f). split;last exact Function. destruct f;cbn[JALRActualResolvedTarget.JALRActualResolvedTarget.code List.In];tauto. }
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb Consume Active NoRedirect.
 have Match:=IMJumpNoRedirectPrediction.IMJumpNoRedirectPrediction.no_redirect_prediction(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)code Code Function Valid NoALU.
 by rewrite Target Match ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)).
Qed.
Theorem compressed_branch_three_views choices inputs initial current records owner issue source fid wbinputs wbstates refinputs refstates op
 (wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)wbinputs wbstates)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+2)wbstates refinputs refstates):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 (FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\ is_zero(Store.acc 42680%num (ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices fid source ->
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num source) ->
 Store.acc 8140%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num source) ->
 Store.acc 8108%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num source) ->
 IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num source)=true ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(ActualRegisterLane.ActualRegisterLane.lane_store wb)7921%num=true ->Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=[::false] ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.branch_op op ->
 is_zero(Store.acc(IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 39(Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
Proof.
 move=>Init Domain Past Slot At Capture PC Prediction Index Compressed Active NoRedirect Checker Cases Selected.
 have History:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Past.
 have[Reset[Flush Consume]]:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.selected_gates choices current wbinputs wbstates refinputs refstates wb reference Checker.
 have Unit:=@IMCExceptionOrdinarySelectedControlEXFU.IMCExceptionOrdinarySelectedControlEXFU.selected_ex_fu choices inputs initial current records Past Init Domain wbinputs wbstates refinputs refstates wb reference owner op Slot Selected.
 have Valid:=EXNormalALUValid.EXNormalALUValid.actual_owner_valid choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner History Slot Flush Unit.
 have Pattern:=CControlReferencePatterns.CControlReferencePatterns.three_view_pattern choices _ _ _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb reference op Selected.
 have Function:=CBRecordedFunction.CBRecordedFunction.same_owner_ex_function choices _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner op Cases History Slot Pattern Unit.
 have Low:extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=[::true;false].
 { rewrite(BranchALUInputSources.BranchALUInputSources.instruction(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))IBFCapturedIMWord.IBFCapturedIMWord.extract_zero ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(erefl true:2<=64)).
   exact(CBranchSourceFields.CBranchSourceFields.low_two op _ Cases Pattern). }
 have Bound:DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.index op<6 by destruct Cases as[Case|Case];subst op;reflexivity.
 have Encoding:extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=
 (if IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num source)then[::true;false]else[::true;true]).
 { by rewrite Compressed. }
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb Consume Active NoRedirect.
 have Match:=EXIMCBranchNoRedirectPrediction.EXIMCBranchNoRedirectPrediction.actual_prediction_matches_resolved choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)owner issue source fid(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.index op)History Slot At Capture PC Prediction Index Bound Function Encoding Valid NoALU.
 by rewrite Target Match.
Qed.
Print Assumptions jump_three_views.
Print Assumptions branch_three_views.
Print Assumptions compressed_jump_three_views.
Print Assumptions compressed_branch_three_views.
End IMCExceptionBRUNoRedirectSelectedRaw.
