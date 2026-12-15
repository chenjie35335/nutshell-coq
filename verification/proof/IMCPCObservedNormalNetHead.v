From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCCapturePCEven IMCNoExceptionExecutionDomain IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCExpectedCursorLedger IMCPCJointHeadInterface IMCPCJointInvariantDraft IMCPCJointSchema IMCPCNetHeadView IMCPCNormalSuccessorFrontier IMCPCObservedNormalNetSuccessorBoundary IMCPCSchemaHeadView IMCRedirectEvenReceipt LoRunPrefixSamples.

Module IMCPCObservedNormalNetHead.
Theorem redirect_head choices inputs initial current receipt child tail cursor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.redirected choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current receipt(child::tail)cursor ->
 low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child.
Proof.
 move=>Init Domain[first[Origin Path]].
 have[retired[records[owner[Run[Link[Eval[Retire[Receipt[Redirect Target]]]]]]]]]:=Origin.
 have[captured[capture_records[Span[RunCapture[Capture[Id[Store ChildPC]]]]]]]:=Path.
 have CaptureEven:=IMCCapturePCEven.IMCCapturePCEven.actual_capture_low_even choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)captured capture_records RunCapture Capture.
 have TargetEven:lsb(low 39(Store.acc 46586%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices retired)))=false.
 { rewrite -Target -ChildPC/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc Store. exact CaptureEven. }
 have Successor:=IMCRedirectEvenReceipt.IMCRedirectEvenReceipt.actual_even choices inputs initial retired records owner receipt Init Domain Run Retire Receipt Redirect TargetEven.
 rewrite Successor(low_low _(leqnn 39)) -Target. exact(Logic.eq_sym ChildPC).
Qed.
Theorem actual_head choices inputs initial current
 (state:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current)child tail owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.observed_first_successor_raw choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current state ->
 IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)=child::tail ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner child=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current owner ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child=low 39(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)).
Proof.
 move=>Init Domain Boundary Carries Shape Owner Observed.
 pose joint:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state.
 unfold IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries in Carries. rewrite Shape/IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry in Carries.
 case Last:(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ joint)=>[receipt|]in Carries;last exact Carries.
 have[Expected Path]:=Carries.
 have Member:List.In child(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ joint)by rewrite Shape;left.
 have[_[_[_[Binding _]]]]:=IMCPCJointSchema.IMCPCJointSchema.live_sources _ _ _ _ _ joint child Member.
 have Source:=Binding owner Owner.
 have ActualObserved:IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.observed_capture choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id child)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store child).
 { exists owner. split;last exact Observed.
   exists(IMCPCJointSchema.IMCPCJointSchema.front_entry _ _ _ _ _ joint),(IMCPCJointSchema.IMCPCJointSchema.front_last _ _ _ _ _ joint),(IMCPCJointSchema.IMCPCJointSchema.front_origins _ _ _ _ _ joint),(IMCPCJointSchema.IMCPCJointSchema.front_items _ _ _ _ _ joint),(IMCPCJointSchema.IMCPCJointSchema.front_sources _ _ _ _ _ joint),(IMCPCJointSchema.IMCPCJointSchema.owners _ _ _ _ _ joint).
   exact(conj(IMCPCJointSchema.IMCPCJointSchema.frontend_history _ _ _ _ _ joint)Source). }
 have NetPC:low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child.
 { destruct Path as[Normal|Redirect].
   - exact(IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.normal_head _ _ _ _ _ _ _ _ _ Boundary Normal ActualObserved).
   - exact(redirect_head choices inputs initial current receipt child tail _ Init Domain Redirect). }
 exact(Logic.eq_trans(Logic.eq_sym NetPC)(Logic.eq_sym Expected)).
Qed.
Definition view_of choices inputs initial current
 (state:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current):=
 IMCPCNetHeadView.IMCPCNetHeadView.view_of choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current
 (IMCPCSchemaHeadView.IMCPCSchemaHeadView.view_of _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)).
Theorem compatible choices inputs initial current
 (state:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.observed_first_successor_raw choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current state ->
 forall c,List.In c(IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _(view_of choices inputs initial current state)) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current c.
Proof.
 move=>Init Domain Boundary Carries.
 apply IMCPCNetHeadView.IMCPCNetHeadView.compatible_from_observed_head.
 move=>child tail owner Shape Owner Observed.
 exact(actual_head choices inputs initial current state child tail owner Init Domain Boundary Carries Shape Owner Observed).
Qed.
End IMCPCObservedNormalNetHead.
