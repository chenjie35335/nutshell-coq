From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion.
From NutProof Require BranchRecordedImmediate EXIssuePayloadHistory JALRTargetSelectionBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone ReferenceRFActiveEffectBindings.
From NutProof Require JumpALUInputTypes.
Module BranchALUInputSources.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module T:=JumpALUInputTypes.JumpALUInputTypes.
Definition connections:seq C.stmt:=[::lo_module_0_stmt_21901;lo_module_0_stmt_56475;lo_module_0_stmt_21902;lo_module_0_stmt_56476].
Definition positions:seq(nat*nat):=[::(171,13);(441,27);(171,14);(441,28)].
Lemma sources:connections=map ReferenceAddPathTypeMembers.reference_type_position_statement positions.
Proof. vm_compute;reflexivity. Qed.
Lemma valid:all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter connections=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma pending st:List.In st connections ->List.In st(C.pending lo_module_0_stmts).
Proof.
 move=>Member. have Full:List.In st lo_module_0_stmts.
 { move:Member. rewrite sources. move=>Member.
   apply List.in_map_iff in Member as[pos[Same At]]. subst st.
   exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member pos(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ valid At)). }
 unfold C.pending. apply List.filter_In. split;first exact Full.
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Local Opaque lo_module_0_stmts C.pending TE.vtyp Store.acc.
Theorem instruction {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 41615%num(A.lane_store view)=C.fit(Fuint 64)(Store.acc 7678%num(A.lane_store view)).
Proof.
 have T0:=T.field_type view 41615%num(Fuint 64)ltac:(cbn[T.typed_fields List.In];tauto).
 have T1:=T.field_type view 8008%num(Fuint 64)ltac:(cbn[T.typed_fields List.In];tauto).
 have First:=A.lane_reference_connection view 41615%num 8008%num 64 ltac:(apply pending;cbn[connections List.In];tauto)T0.
 have Second:=A.lane_reference_connection view 8008%num 7678%num 64 ltac:(apply pending;cbn[connections List.In];tauto)T1.
 by rewrite First Second P.fit_idempotent.
Qed.
Theorem pc {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 41614%num(A.lane_store view)=C.fit(Fuint 39)(Store.acc 7676%num(A.lane_store view)).
Proof.
 have T0:=T.field_type view 41614%num(Fuint 39)ltac:(cbn[T.typed_fields List.In];tauto).
 have T1:=T.field_type view 8007%num(Fuint 39)ltac:(cbn[T.typed_fields List.In];tauto).
 have First:=A.lane_reference_connection view 41614%num 8007%num 39 ltac:(apply pending;cbn[connections List.In];tauto)T0.
 have Second:=A.lane_reference_connection view 8007%num 7676%num 39 ltac:(apply pending;cbn[connections List.In];tauto)T1.
 by rewrite First Second P.fit_idempotent.
Qed.
Print Assumptions instruction.
End BranchALUInputSources.
