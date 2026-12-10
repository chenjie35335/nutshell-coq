From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require MisaReferenceActualChoice MisaRegisterStep MisaUpdateExpressions ReferenceMisaCSRRWICommit MisaReferenceInitialValue ReferenceMscratchReadBindings ReferenceMscratchReadTypes ParameterizedRFTransitionCone.
Module MisaReferenceClockEffects.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module I:=MisaReferenceInitialValue.MisaReferenceInitialValue.
Definition positions:seq nat:=[::54643].
Definition statements:seq C.stmt:=[::lo_module_0_stmt_54643].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env.
Lemma pending:List.In lo_module_0_stmt_54643(C.pending lo_module_0_stmts).
Proof.
 unfold C.pending. apply List.filter_In. split.
 - apply(selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n Member. exact(OX_N.all_list_member _ _ _ _ bounds Member).
   + rewrite slice. by left.
 - exact(OX_N.all_list_member _ _ _ _ filters ltac:(unfold statements;left;reflexivity)).
Qed.
Local Opaque C.pending.
Lemma actual_old {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 14662%num(A.lane_store view)=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store view)).
Proof.
 have WireType:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.declaration_type view 9698%num(Fuint 64)ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.declarations;do 30 right;left;reflexivity).
 have Alias:=A.lane_reference_connection view 9698%num 9697%num 64 pending WireType.
 have Node:=V.view_nodes view 14662%num(@Eref VarOrder.T 9698%num)ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 2 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Saved. rewrite WireType in Saved. change(Store.acc 14662%num(A.lane_store view)=C.fit(Fuint 64)(Store.acc 9698%num(A.lane_store view)))in Saved.
 by rewrite Saved Alias P.fit_idempotent.
Qed.
Lemma actual_next {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 9697%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 8902%num(A.lane_store view))then
 match S.choice_10205(A.lane_store view)with
 |None=>C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store view))
 |Some op=>C.fit(Fuint 64)(Store.acc(S.data_id op)(A.lane_store view))end
 else I.initial.
Proof.
 have Next:=MisaRegisterStep.MisaRegisterStep.misa_reference_next view.
 change(Store.acc 9697%num(C.next_registers(V.view_state view))=C.fit(Fuint 64)(C.value MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select(A.lane_store view)(V.view_types view)))in Next.
 rewrite(MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select_value _ _(ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.init_type view)(ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.output_type view))(I.actual_initial view)in Next.
 rewrite Next. case Reset:(is_zero(Store.acc 8902%num(A.lane_store view)));last reflexivity.
 rewrite(S.actual_output_payload view)P.fit_idempotent.
 case Choice:(S.choice_10205(A.lane_store view))=>[op|];first reflexivity.
 by rewrite /S.payload(actual_old view)P.fit_idempotent.
Qed.
Lemma selected_checker_valid store op:S.choice_10205 store=Some op ->is_zero(Store.acc 9772%num store)=false.
Proof.
 rewrite /S.choice_10205 /S.choice_14580.
 case Valid:(is_zero(Store.acc 9772%num store));last by move=>_.
 discriminate.
Qed.
Print Assumptions actual_old.
Print Assumptions actual_next.
End MisaReferenceClockEffects.
