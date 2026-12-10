From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionMemoryReachedPoint IMNoExceptionExecutionDomain FrontendIMStrictJointRun ReferenceFrontendIMCSRChoice.
Module IMNoExceptionMemoryDecodedIM.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module I:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Theorem reached_decoded choices inputs initial id older edge_inputs states
 (view:V.edge_view choices(F.Cycle id)older edge_inputs states):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(Prefix.samples inputs)id(A.lane_store view) ->
 is_zero(Store.acc 9772%num(A.lane_store view))=false ->
 I.im_word(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Init Domain Reached Valid.
 have[current[records[Execution[Cycle Source]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial id(A.lane_store view)Init Reached.
 have[_ RawIM]:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.valid_im_at_point choices _ initial _ Init(D.im_domain choices _ _ Domain)current records Execution.
 have CurrentValid:is_zero(Store.acc 9772%num(A.lane_store(P.actual choices current)))=false by rewrite -Source.
 have Raw:=RawIM CurrentValid. rewrite -Source in Raw.
 exact(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view Raw Valid).
Qed.
End IMNoExceptionMemoryDecodedIM.
Print Assumptions IMNoExceptionMemoryDecodedIM.reached_decoded.
