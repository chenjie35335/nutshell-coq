From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require MisaReferenceActualChoice MisaRegisterStep MisaUpdateExpressions ReferenceMisaCSRRWICommit MisaReferenceInitialValue ReferenceMscratchReadBindings ReferenceMscratchReadTypes ParameterizedRFTransitionCone.
Module MisaReferenceClockEffects.






Definition positions:seq nat:=[::54643].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_54643].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma pending:List.In lo_module_0_stmt_54643(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - apply(selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n Member. exact(OX_N.all_list_member _ _ _ _ bounds Member).
   + rewrite slice. by left.
 - exact(OX_N.all_list_member _ _ _ _ filters ltac:(unfold statements;left;reflexivity)).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Lemma actual_old {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 14662%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9697%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have WireType:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.declaration_type view 9698%num(Fuint 64)ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.declarations;do 30 right;left;reflexivity).
 have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9698%num 9697%num 64 pending WireType.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14662%num(@Eref VarOrder.T 9698%num)ltac:(apply ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.pending;unfold ReferenceMscratchReadBindings.ReferenceMscratchReadBindings.statements;do 2 right;left;reflexivity).
 have[Q Saved]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Saved. rewrite WireType in Saved. change(Store.acc 14662%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9698%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Saved.
 by rewrite Saved Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma actual_next {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 9697%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 match NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)with
 |None=>firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9697%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 |Some op=>firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.data_id op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))end
 else NutProof.MisaReferenceInitialValue.MisaReferenceInitialValue.initial.
Proof.
 have Next:=MisaRegisterStep.MisaRegisterStep.misa_reference_next view.
 change(Store.acc 9697%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.LoCircuit.LoCircuit.value MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))in Next.
 rewrite(MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select_value _ _(ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.init_type view)(ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.output_type view))(NutProof.MisaReferenceInitialValue.MisaReferenceInitialValue.actual_initial view)in Next.
 rewrite Next. case Reset:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 rewrite(NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.actual_output_payload view)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 case Choice:(NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=>[op|];first reflexivity.
 by rewrite /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.payload(actual_old view)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma selected_checker_valid store op:NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205 store=Some op ->is_zero(Store.acc 9772%num store)=false.
Proof.
 rewrite /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_14580.
 case Valid:(is_zero(Store.acc 9772%num store));last by move=>_.
 discriminate.
Qed.
Print Assumptions actual_old.
Print Assumptions actual_next.
End MisaReferenceClockEffects.
