From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require MisaSameOwnerImmediateOverwrite MisaRegisterBindings MisaRegisterStep MisaOldStateFeedback MscratchHistoryFrames MisaActualWrite MisaUpdateExpressions MisaInitialConstants MisaInitialNodeValues MisaInitialEdgeValues MisaReferenceInitialValue ReferenceMisaCSRRWICommit CSRResetBubbles MisaRegisterObservation ParameterizedRFTransitionCone.
Module MisaResetOverwriteAnchors.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=MisaRegisterBindings.MisaRegisterBindings.
Module I:=MisaReferenceInitialValue.MisaReferenceInitialValue.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env nut_initial_known TE.vtyp.
Lemma dut_pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 41911%num)nut_pending.
Proof. exact(MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ B.misa_dut_initial_known). Qed.
Lemma adjacent_dut choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 41911%num(A.lane_store after)=Store.acc 41911%num(C.next_registers(V.view_state before)).
Proof.
 exact(A.lane_current_carry after 41911%num 64 41545%num B.misa_dut_decl_prefix B.misa_dut_decl_suffix(V.view_state before)(V.view_root before)B.misa_dut_decl_split B.misa_dut_decl_after dut_pending_frame).
Qed.
Lemma actual_dut_initializer {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 41986%num(A.lane_store view)=I.initial.
Proof.
 have Init:=MisaInitialNodeValues.MisaInitialNodeValues.dut_initial_from_nodes choices phase[::](V.view_types view)(A.lane_store view)
 (MisaInitialEdgeValues.MisaInitialEdgeValues.node_cone_on_edge view MisaInitialConstants.MisaInitialConstants.dut_cone MisaInitialEdgeValues.MisaInitialEdgeValues.dut_nodes MisaInitialEdgeValues.MisaInitialEdgeValues.dut_pending).
 rewrite MisaInitialConstants.MisaInitialConstants.initial_values_equal I.closed_initial in Init. exact Init.
Qed.
Theorem reset_next_common {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 41544%num(A.lane_store view))=false ->
 Store.acc 41911%num(C.next_registers(V.view_state view))=I.initial /\
 Store.acc 9697%num(C.next_registers(V.view_state view))=I.initial.
Proof.
 move=>Reset.
 have TI:=MisaActualWrite.MisaActualWrite.actual_type64 view 41986%num ltac:(unfold MisaActualWriteBindings.MisaActualWriteBindings.targets64;left;reflexivity).
 have TW:=MisaActualWrite.MisaActualWrite.actual_type64 view 41985%num ltac:(unfold MisaActualWriteBindings.MisaActualWriteBindings.targets64;do 6 right;left;reflexivity).
 have Dut:=MisaRegisterStep.MisaRegisterStep.misa_dut_next view.
 change(Store.acc 41911%num(C.next_registers(V.view_state view))=C.fit(Fuint 64)(C.value MisaUpdateExpressions.MisaUpdateExpressions.reset_select(A.lane_store view)(V.view_types view)))in Dut.
 rewrite(MisaUpdateExpressions.MisaUpdateExpressions.reset_select_value _ _ TI TW)Reset(actual_dut_initializer view)in Dut.
 have Ref:=MisaRegisterStep.MisaRegisterStep.misa_reference_next view.
 change(Store.acc 9697%num(C.next_registers(V.view_state view))=C.fit(Fuint 64)(C.value MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select(A.lane_store view)(V.view_types view)))in Ref.
 rewrite(MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select_value _ _ (ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.init_type view)(ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.output_type view))(CSRResetBubbles.CSRResetBubbles.resets_equal view)Reset(I.actual_initial view)in Ref.
 split;[exact Dut|exact Ref].
Qed.
Theorem reset_recovers_common_registers choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 41544%num(A.lane_store before))=false ->
 Store.acc 41911%num(A.lane_store after)=I.initial /\Store.acc 9697%num(A.lane_store after)=I.initial.
Proof.
 move=>Reset. have[Dut Ref]:=reset_next_common before Reset.
 rewrite(adjacent_dut choices p0 p1 older i0 s0 i1 s1 before after)(MisaOldStateFeedback.MisaOldStateFeedback.adjacent_reference choices p0 p1 older i0 s0 i1 s1 before after).
 exact(conj Dut Ref).
Qed.
(* The shared immediate write itself seeds the observed equality; no old
   equality premise or assumed previous predicate appears in this theorem. *)
Theorem overwrite_recovers_original_predicate choices k older i0 s0 i1 s1 i2 s2 i3 s3 tokens stores owner
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (checker:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)s2 i3 s3):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 43903%num(A.lane_store dut))=false ->
 MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205(A.lane_store checker)=Some MisaReferenceActualChoice.MisaReferenceActualChoice.RWI ->
 exists zimm,size zimm = 5 /\
 Store.acc 41912%num(A.lane_store checker)=zext 59 zimm /\
 Store.acc 9848%num(A.lane_store checker)=zext 59 zimm /\
 Store.acc 8704%num(A.lane_store checker)=[::true] /\
 Store.acc 9697%num(A.lane_store after)=
 (if is_zero(Store.acc 8902%num(A.lane_store checker))then zext 59 zimm else I.initial).
Proof.
 move=>History Slot Active Selected.
 have[zimm[Width[Operation[DutAddress[RefAddress[Zimm[Index[DutNew[RefNew RefNext]]]]]]]]]:=MisaSameOwnerImmediateOverwrite.MisaSameOwnerImmediateOverwrite.actual_overwrite_agreement choices k older i0 s0 i1 s1 i2 s2 tokens stores owner dut middle checker History Slot Active Selected.
 have Carry:=adjacent_dut choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 dut middle.
 have Delay:=MisaOldStateFeedback.MisaOldStateFeedback.adjacent_delay choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)s0 i1 s1 i2 s2 middle checker.
 have Wide:size(zext 59 zimm) = 64 by rewrite size_zext Width.
 rewrite Carry DutNew(P.fit_at_width _ _ Wide)in Delay.
 have ObservedWidth:size(Store.acc 41912%num(A.lane_store checker)) = 64 by rewrite Delay Wide.
 have Equal:Store.acc 41912%num(A.lane_store checker)=Store.acc 9848%num(A.lane_store checker)by rewrite Delay RefNew.
 have Predicate:=MisaRegisterObservation.MisaRegisterObservation.aligned_delay_predicate checker ObservedWidth Equal.
 have RefCarry:=MisaOldStateFeedback.MisaOldStateFeedback.adjacent_reference choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)(LoFormalExpr.LoFormalExpr.Cycle k.+3)s1 i2 s2 i3 s3 checker after.
 exists zimm. split;first exact Width. split;first exact Delay. split;first exact RefNew. split;first exact Predicate.
 by rewrite RefCarry RefNext.
Qed.
Print Assumptions reset_recovers_common_registers.
Print Assumptions overwrite_recovers_original_predicate.
End MisaResetOverwriteAnchors.
