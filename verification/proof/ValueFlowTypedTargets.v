From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ValueFlowCertificates.
Module ValueFlowTypedTargets.
Definition check_typed_value_target target expected_type expected_word (result:option (TE.env*Store.t)) :=
 match result with Some (table,values) => match TE.find target table with
 | Some typ => (typ == expected_type) && (Store.acc target values == expected_word)
 | None => false end | None => false end.
Theorem checked_typed_value_target_sound fields statements target expected_type expected_word choices phase path actual_types actual_store :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts actual_types actual_store fields ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path actual_types actual_store) statements ->
 check_typed_value_target target expected_type expected_word
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow fields statements) = true ->
 TE.vtyp target actual_types = expected_type /\ Store.acc target actual_store = expected_word.
Proof.
 move=> Frontiers Equations Check.
 unfold ValueFlowCertificates.ValueFlowCertificates.run_value_flow in Check.
 case Seed: (ValueFlowCertificates.ValueFlowCertificates.frontier_tables fields) => [table values] in Check.
 case Run: (ValueFlowCertificates.ValueFlowCertificates.propagate_node_values statements table values)
 => [[final_types final_values]|] in Check; last discriminate.
 have Initial := ValueFlowCertificates.ValueFlowCertificates.frontier_tables_agree fields actual_types actual_store Frontiers.
 rewrite Seed in Initial. cbn in Initial.
 have [Types Values] := ValueFlowCertificates.ValueFlowCertificates.propagated_values_agree statements choices phase path
 actual_types actual_store Equations table values final_types final_values Initial Run.
 cbn [check_typed_value_target] in Check.
 case Found: (TE.find target final_types) => [typ|] in Check; last discriminate.
 move/andP: Check => [/eqP Typ /eqP Word]. split.
 - rewrite -Typ. exact (Types target typ Found).
 - rewrite (Values target typ Found). exact Word.
Qed.
Print Assumptions checked_typed_value_target_sound.
End ValueFlowTypedTargets.
