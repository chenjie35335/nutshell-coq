From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionMemoryReachedPoint IMNoExceptionExecutionDomain FrontendIMStrictJointRun ReferenceFrontendIMCSRChoice.
Module IMNoExceptionMemoryDecodedIM.









Theorem reached_decoded choices inputs initial id older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle id)older edge_inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Init Domain Reached Valid.
 have[current[records[Execution[Cycle Source]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial id(ActualRegisterLane.ActualRegisterLane.lane_store view)Init Reached.
 have[_ RawIM]:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.valid_im_at_point choices _ initial _ Init(IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.im_domain choices _ _ Domain)current records Execution.
 have CurrentValid:is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false by rewrite -Source.
 have Raw:=RawIM CurrentValid. rewrite -Source in Raw.
 exact(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view Raw Valid).
Qed.
End IMNoExceptionMemoryDecodedIM.
Print Assumptions IMNoExceptionMemoryDecodedIM.reached_decoded.
