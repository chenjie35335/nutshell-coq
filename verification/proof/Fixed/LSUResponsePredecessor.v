From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 LSUResponseStateCone LSUResponseTransition.
Module LSUResponsePredecessor.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module K := LSUResponseStateCone.LSUResponseStateCone.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma encoded_three finish enable valid reqready ready reqvalid pf partial a b :
 C.fit (Fuint 2) (from_nat 2 (K.next finish enable valid reqready ready reqvalid pf partial a b)) = [::true;true] ->
 ready = true /\ valid = true /\ partial = true /\ a = false /\ b = true.
Proof.
 destruct finish,enable,valid,reqready,ready,reqvalid,pf,partial,a,b;
 vm_compute; intros Eq; try discriminate; repeat split; reflexivity.
Qed.
Lemma frontier_value te store front id typ word :
 V.frontier_facts te store front -> List.In (id,(typ,word)) front -> Store.acc id store = word.
Proof.
 move=> Facts Member. unfold V.frontier_facts in Facts.
 exact (proj2 ((proj1 (List.Forall_forall _ _) Facts) _ Member)).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem actual choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80458%num (C.next_registers (view_state view)) = [::true;true] ->
 Store.acc 80458%num (lane_store view) = [::false;true] /\
 Store.acc 80161%num (lane_store view) = [::true] /\
 Store.acc 80190%num (lane_store view) = [::true] /\
 Store.acc 80519%num (lane_store view) = [::true].
Proof.
 move=> Init Trace Partial.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Next]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Trace.
 rewrite Partial in Next.
 case Reset:(is_zero (Store.acc 80175%num (lane_store view))) in Next; last discriminate.
 have [Ready [Valid [Part [A B]]]] := encoded_three finish enable valid reqready ready reqvalid pf partial a b (Logic.eq_sym Next).
 subst ready valid partial a b.
 repeat split; eapply frontier_value; try exact Front; unfold K.frontier; cbn [List.In]; tauto.
Qed.
Print Assumptions actual.
End LSUResponsePredecessor.
