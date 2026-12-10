From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCObservedNormalNetSuccessorBoundary IMCFCapturePCEven IMRedirectEvenReceipt IMPCSchemaHeadView IMPCNetHeadView.
Module IMPCObservedNormalNetHead.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module SF:=IMPCNormalSuccessorFrontier.IMPCNormalSuccessorFrontier.
Module Net:=IMPCObservedNormalNetSuccessorBoundary.IMPCObservedNormalNetSuccessorBoundary.
Theorem redirect_head choices inputs initial current receipt child tail cursor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 SF.redirected choices initial(Prefix.samples inputs)current receipt(child::tail)cursor ->
 low 39(E.retired_successor receipt)=J.cell_pc child.
Proof.
 move=>Init Domain[first[Origin Path]].
 have[retired[records[owner[Run[Link[Eval[Retire[Receipt[Redirect Target]]]]]]]]]:=Origin.
 have[captured[capture_records[Span[RunCapture[Capture[Id[Store ChildPC]]]]]]]:=Path.
 have CaptureEven:=IMCFCapturePCEven.IMCFCapturePCEven.actual_capture_low_even choices initial(Prefix.samples inputs)captured capture_records RunCapture(D.im_domain _ _ _ Domain)Capture.
 have TargetEven:lsb(low 39(Store.acc 46586%num(Debt.point_store choices retired)))=false.
 { rewrite -Target -ChildPC/J.cell_pc Store. exact CaptureEven. }
 have Successor:=IMRedirectEvenReceipt.IMRedirectEvenReceipt.actual_even choices inputs initial retired records owner receipt Init Domain Run Retire Receipt Redirect TargetEven.
 rewrite Successor(low_low _(leqnn 39)) -Target. exact(Logic.eq_sym ChildPC).
Qed.
Theorem actual_head choices inputs initial current
 (state:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)current)child tail owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->Net.observed_first_successor_raw choices initial(Prefix.samples inputs) ->
 SF.carries choices initial(Prefix.samples inputs)current state ->
 K.cells _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state)=child::tail ->
 J.cell_owner child=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)current owner ->
 J.cell_pc child=low 39(K.expected _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state)).
Proof.
 move=>Init Domain Boundary Carries Shape Owner Observed.
 pose joint:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state.
 unfold SF.carries in Carries. rewrite Shape/SF.entry in Carries.
 case Last:(K.last_retired _ _ _ _ _ joint)=>[receipt|]in Carries;last exact Carries.
 have[Expected Path]:=Carries.
 have Member:List.In child(K.cells _ _ _ _ _ joint)by rewrite Shape;left.
 have[_[_[_[Binding _]]]]:=K.live_sources _ _ _ _ _ joint child Member.
 have Source:=Binding owner Owner.
 have ActualObserved:Net.observed_capture choices initial(Prefix.samples inputs)current(J.capture_id child)(J.capture_store child).
 { exists owner. split;last exact Observed.
   exists(K.front_entry _ _ _ _ _ joint),(K.front_last _ _ _ _ _ joint),(K.front_origins _ _ _ _ _ joint),(K.front_items _ _ _ _ _ joint),(K.front_sources _ _ _ _ _ joint),(K.owners _ _ _ _ _ joint).
   exact(conj(K.frontend_history _ _ _ _ _ joint)Source). }
 have NetPC:low 39(E.retired_successor receipt)=J.cell_pc child.
 { destruct Path as[Normal|Redirect].
   - exact(Net.normal_head _ _ _ _ _ _ _ _ _ Boundary Normal ActualObserved).
   - exact(redirect_head choices inputs initial current receipt child tail _ Init Domain Redirect). }
 exact(Logic.eq_trans(Logic.eq_sym NetPC)(Logic.eq_sym Expected)).
Qed.
Definition view_of choices inputs initial current
 (state:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)current):=
 IMPCNetHeadView.IMPCNetHeadView.view_of choices initial(Prefix.samples inputs)current
 (IMPCSchemaHeadView.IMPCSchemaHeadView.view_of _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state)).
Theorem compatible choices inputs initial current
 (state:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)current):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->Net.observed_first_successor_raw choices initial(Prefix.samples inputs) ->
 SF.carries choices initial(Prefix.samples inputs)current state ->
 forall c,List.In c(IMPCJointHeadInterface.IMPCJointHeadInterface.cells _ _ _ _(view_of choices inputs initial current state)) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)current c.
Proof.
 move=>Init Domain Boundary Carries.
 apply IMPCNetHeadView.IMPCNetHeadView.compatible_from_observed_head.
 move=>child tail owner Shape Owner Observed.
 exact(actual_head choices inputs initial current state child tail owner Init Domain Boundary Carries Shape Owner Observed).
Qed.
Print Assumptions actual_head.
End IMPCObservedNormalNetHead.
