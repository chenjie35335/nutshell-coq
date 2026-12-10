From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceInstructionNormalization ReferenceInstructionNormalizationBindings ReferenceSoftwareCSRBindings ReferenceSoftwareCSRIMStrictRun DUTSoftwareCSRBindings IMNoExceptionMemoryReachedPoint IMNoExceptionExecutionDomain DUTMemoryReportWidthOwnerExecution LoRunPrefixSamples ActualRegisterLane ParameterizedRFTransitionCone.
Module IMReferenceMemoryNormalization.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.
Module N:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Local Opaque lo_module_0_stmts C.type_env C.reg_ids TE.vtyp.
Lemma actual_satp_root {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc 9649%num(A.lane_store view)=zeros 64 ->
 Store.acc 14638%num(A.lane_store view)=zeros 64.
Proof.
 move=>Current.
 have WireType:=N.wire_type view 9650%num(Fuint 64)ltac:(cbn[ReferenceInstructionNormalizationBindings.ReferenceInstructionNormalizationBindings.wires List.In];tauto).
 have Wire:=A.lane_reference_connection view 9650%num 9649%num 64
 ltac:(apply B.pending;cbn[B.statements List.In];tauto)WireType.
 have[_ Root]:=P.node_legacy _ _ _ _ _ _ _
 (V.view_nodes view 14638%num(@Eref VarOrder.T 9650%num)
 ltac:(apply B.pending;cbn[B.statements List.In];tauto))Logic.eq_refl.
 change(Store.acc 14638%num(A.lane_store view)=C.fit(TE.vtyp 9650%num(V.view_types view))(Store.acc 9650%num(A.lane_store view)))in Root.
 rewrite Root WireType Wire Current.
 by rewrite !P.fit_uint_low !low_zeros.
Qed.
Lemma root_zero_unblocked store:
 Store.acc 14638%num store=zeros 64 -> N.blocked store=false.
Proof.
 move=>Zero. rewrite /N.blocked /N.translation_active Zero.
 have Nibble:extract 63 60(zeros 64)=[::false;false;false;false]by vm_compute.
 by rewrite Nibble /=.
Qed.
Theorem reached_unblocked choices inputs initial id source:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 N.blocked source=false.
Proof.
 move=>Init Domain Reached.
 have[current[records[Execution[Cycle Source]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial id source Init Reached.
 have Satp:=ReferenceSoftwareCSRIMStrictRun.ReferenceSoftwareCSRIMStrictRun.actual_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)Init(D.im_domain choices _ _ Domain)current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp.
 rewrite Source. apply root_zero_unblocked.
 exact(actual_satp_root(E.actual choices current)Satp).
Qed.
End IMReferenceMemoryNormalization.
Print Assumptions IMReferenceMemoryNormalization.reached_unblocked.
