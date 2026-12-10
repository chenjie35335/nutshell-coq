From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCConcreteCausalLedger IBFExtraPNPCCrossingCompatibility IBFIdleRetainedNoForcePCStep IBFExtraEffectiveOffset.
Module IMPCForceBirthSound.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module X:=IBFExtraPNPCCrossingCompatibility.IBFExtraPNPCCrossingCompatibility.
Module I:=IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.
Module Fields:=FetchQueueFields.FetchQueueFields.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma idle_compatible{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 51294%num(A.lane_store view)=from_nat 2 0 ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 2 ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 extract 38 3(Store.acc 46564%num(A.lane_store view))=extract 38 3(Store.acc 46566%num(A.lane_store view)) ->
 X.crossing_pc view=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(A.lane_store view))(from_nat 3 4)).
Proof.
 move=>State Offset Mask Compatible.
 have PC:=A.lane_reference_connection view 46566%num 46565%num 39
 ltac:(apply(Fields.connection_pending 15598 46566%num 46565%num);cbn[Fields.connections List.In];tauto)
 ltac:(apply Fields.field_type;cbn[Fields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46566%num(A.lane_store view))=39 by rewrite PC Fit.fit_uint_low size_low.
 have Normal:low 39(Store.acc 46566%num(A.lane_store view))=Store.acc 46566%num(A.lane_store view) by rewrite -{1}Width low_size.
 have Parts:=I.packet_parts _ Width(I.idle_input_offset view State Offset).
 have Advance:=IBFExtraSamePacketPCAdvance.IBFExtraSamePacketPCAdvance.two_plus_four _ (size_extract 38 3(Store.acc 46566%num(A.lane_store view))).
 rewrite Parts in Advance.
 rewrite/X.crossing_pc Compatible(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc view State Mask)Normal Advance.
 apply Fit.fit_at_width. by rewrite size_cat size_from_nat size_extract.
Qed.
Theorem actual_compatible choices initial whole parent records:
 S.execution choices initial whole parent records ->D.domain choices initial whole ->
 F.capturing(Debt.point_store choices parent) ->Debt.force_shape(Debt.point_store choices parent) ->
 J.raw_compatibility(J.ForceUpper(P.cycle choices parent)(Debt.point_store choices parent)) ->
 low 39(Debt.plus4(Debt.point_store choices parent))=
 low 39(IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.crossing_pc choices parent).
Proof.
 move=>Run Domain Capture[State[Offset[Branch Force]]]Compatible.
 have[_[_[_[_[Mask _]]]]]:=F.actual_capture choices initial whole parent records Run Domain Capture.
 have Same:X.crossing_pc(P.actual choices parent)=Debt.plus4(Debt.point_store choices parent).
 { destruct State as[Idle|Extra].
   - exact(idle_compatible(P.actual choices parent)Idle Offset Mask Compatible).
   - have OldOffset:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.actual_offset choices initial whole parent records Run Extra Offset.
     exact(proj2(X.actual_iff(P.actual choices parent)Extra OldOffset Mask)Compatible). }
 exact(f_equal(low 39)(Logic.eq_sym Same)).
Qed.
Print Assumptions actual_compatible.
End IMPCForceBirthSound.
