From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaRegisterStep MisaUpdateExpressions MisaReferenceInitialValue ReferenceMisaCSRRWICommit MisaReferenceActualChoice MisaOldStateFeedback MisaInitialRegisterSeeds MisaResetEpochRecovery CSRResetBubbles MisaResetOverwriteAnchors ParameterizedRFTransitionCone.
Module MisaLagNextRelation.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module I:=MisaReferenceInitialValue.MisaReferenceInitialValue.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module O:=MisaOldStateFeedback.MisaOldStateFeedback.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition expected(previous current:Store.t):bits:=
 if is_zero(Store.acc 41544%num current)then
  if is_zero(Store.acc 41544%num previous)then C.fit(Fuint 64)(Store.acc 41911%num previous)else I.initial
 else I.initial.
Definition relation {choices p0 p1 older i0 s0 i1 s1}
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):Prop:=
 Store.acc 9697%num(C.next_registers(V.view_state after))=expected(A.lane_store before)(A.lane_store after).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma reference_next_output {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 9697%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 41544%num(A.lane_store view))then Store.acc 9848%num(A.lane_store view)else I.initial.
Proof.
 have Next:=MisaRegisterStep.MisaRegisterStep.misa_reference_next view.
 change(Store.acc 9697%num(C.next_registers(V.view_state view))=C.fit(Fuint 64)(C.value MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select(A.lane_store view)(V.view_types view)))in Next.
 rewrite(MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select_value _ _(ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.init_type view)(ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.output_type view))(I.actual_initial view)(CSRResetBubbles.CSRResetBubbles.resets_equal view)in Next.
 have Width:size(Store.acc 9848%num(A.lane_store view)) = 64 by rewrite(S.actual_output_payload view)P.fit_uint_low size_low.
 rewrite Next. case:(is_zero(Store.acc 41544%num(A.lane_store view)));last reflexivity.
 exact(P.fit_at_width _ _ Width).
Qed.
(* This is an induction transport lemma: the previous next-state relation
   is the IH to prove, never a proposed environment condition on old CSR. *)
Lemma prior_relation_old choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:V.edge_view choices p0 older i0 s0)(middle:V.edge_view choices p1 s0 i1 s1)(current:V.edge_view choices p2 s1 i2 s2):
 relation before middle ->is_zero(Store.acc 41544%num(A.lane_store before))=true ->
 is_zero(Store.acc 41544%num(A.lane_store middle))=true ->
 Store.acc 9697%num(A.lane_store current)=C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store before)).
Proof.
 move=>IH BeforeClear MiddleClear.
 rewrite(O.adjacent_reference choices p1 p2 s0 i1 s1 i2 s2 middle current)IH /expected MiddleClear BeforeClear. reflexivity.
Qed.
Theorem initial_two_relation choices initial_inputs initial k i0 s0 p1 i1 s1
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial i0 s0)(middle:V.edge_view choices p1 s0 i1 s1):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->relation before middle.
Proof.
 move=>Initialize.
 have[Invalid0 Invalid1]:=CSRResetBubbles.CSRResetBubbles.first_two_bubbles choices initial_inputs initial k i0 s0 p1 i1 s1 before middle Initialize.
 have Dut:=MisaInitialRegisterSeeds.MisaInitialRegisterSeeds.first_dut choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)i0 s0 before Initialize.
 have Ref:=MisaInitialRegisterSeeds.MisaInitialRegisterSeeds.first_reference choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)i0 s0 before Initialize.
 have Current:Store.acc 9697%num(A.lane_store middle)=
 (if is_zero(Store.acc 41544%num(A.lane_store before))then MisaInitialRegisterSeeds.MisaInitialRegisterSeeds.seed else I.initial).
 { rewrite(O.adjacent_reference choices(LoFormalExpr.LoFormalExpr.Cycle k)p1 initial i0 s0 i1 s1 before middle)(reference_next_output before)(MisaResetEpochRecovery.MisaResetEpochRecovery.invalid_output before Invalid0)Ref.
   by case:(is_zero(Store.acc 41544%num(A.lane_store before))). }
 unfold relation,expected. rewrite(reference_next_output middle)(MisaResetEpochRecovery.MisaResetEpochRecovery.invalid_output middle Invalid1)Current Dut.
 by case:(is_zero(Store.acc 41544%num(A.lane_store middle)));case:(is_zero(Store.acc 41544%num(A.lane_store before))).
Qed.
Theorem actual_reset_relation choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:V.edge_view choices p0 older i0 s0)(middle:V.edge_view choices p1 s0 i1 s1)(current:V.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 41544%num(A.lane_store before))=false ->relation middle current.
Proof.
 move=>Reset.
 have[Dut[Ref[Delayed[Current[Output[Next Predicate]]]]]]:=MisaResetEpochRecovery.MisaResetEpochRecovery.actual_reset_recovers_observation choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before middle current Reset.
 unfold relation,expected. rewrite Next Dut.
 by case:(is_zero(Store.acc 41544%num(A.lane_store current)));case:(is_zero(Store.acc 41544%num(A.lane_store middle))).
Qed.
Print Assumptions initial_two_relation.
Print Assumptions actual_reset_relation.
Print Assumptions prior_relation_old.
End MisaLagNextRelation.
