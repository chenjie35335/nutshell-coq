From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRetainedOwnerStable DUTLSUPartialFlagStable EXMemoryRequestPipelineTrace EXMemoryRequestPipelineOwner EXIssuePayloadHistory EXFunctionFUHistory DUTLSUInputLive DUTLSUIdleInputsStable DUTLSURequestProperties DUTMemoryReportRequestOwner.
Module EXMemoryRetainedPartialFlag.
Theorem owner_preserves_partial q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)e id :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores e ->DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e) ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 45304%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)=Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Initialize Along History Witness Reached Captured Slot Flush.
 have[FU[Input[Read[Write[EqualF[EqualA[EqualV EqualM]]]]]]]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs view e id Initialize Along History Witness Reached Captured Slot Flush.
 destruct Witness as[older[pinputs[pstates[ptokens[pstores[pview[PastOrigin[Source[Token[Maps Gate]]]]]]]]]].
 rewrite Source in EqualF,EqualV |- *.
 exact(DUTLSUPartialFlagStable.DUTLSUPartialFlagStable.same_inputs_same_partial pview view EqualV EqualF).
Qed.
Print Assumptions owner_preserves_partial.
End EXMemoryRetainedPartialFlag.
