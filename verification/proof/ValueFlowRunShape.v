From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ValueFlowCertificates.
Module ValueFlowRunShape.

Fixpoint propagate statements table:option TE.env:=
 match statements with
 |[::]=>Some table
 |Snode sink body::rest=>
 if LoFormalExpr.LoFormalExpr.invalid_free body&&NutProof.ValueFlowCertificates.ValueFlowCertificates.value_dependencies_ready body table then
 propagate rest(TE.add sink(LoFirrtl.type_of_fexpr body table)table)
 else None
 |_=>None end.
Theorem total statements:
 forall table final_types,propagate statements table=Some final_types ->
 forall values,exists final_values,
 NutProof.ValueFlowCertificates.ValueFlowCertificates.propagate_node_values statements table values=Some(final_types,final_values).
Proof.
 induction statements as[|head rest IH];move=>table final_types Shape values.
 - cbn[propagate]in Shape. injection Shape as Equal. subst final_types.
   exists values. reflexivity.
 - destruct head as[|wire typ|reg|mem|inst|sink body|sink body|sink|condition yes no|clk en ret];try discriminate Shape.
   cbn[propagate]in Shape.
   case Ready:(LoFormalExpr.LoFormalExpr.invalid_free body&&NutProof.ValueFlowCertificates.ValueFlowCertificates.value_dependencies_ready body table)in Shape;last discriminate Shape.
   have[final_values Run]:=IH _ _ Shape(Store.upd sink(LoCircuit.LoCircuit.fit(LoFirrtl.type_of_fexpr body table)(LoCircuit.LoCircuit.value body values table))values).
   exists final_values. cbn[NutProof.ValueFlowCertificates.ValueFlowCertificates.propagate_node_values]. by rewrite Ready.
Qed.
Theorem projects statements:
 forall table values final_types final_values,
 NutProof.ValueFlowCertificates.ValueFlowCertificates.propagate_node_values statements table values=Some(final_types,final_values) ->
 propagate statements table=Some final_types.
Proof.
 induction statements as[|head rest IH];move=>table values final_types final_values Run.
 - cbn[NutProof.ValueFlowCertificates.ValueFlowCertificates.propagate_node_values]in Run. injection Run as Equal Other. subst final_types. reflexivity.
 - destruct head as[|wire typ|reg|mem|inst|sink body|sink body|sink|condition yes no|clk en ret];try discriminate Run.
   cbn[NutProof.ValueFlowCertificates.ValueFlowCertificates.propagate_node_values]in Run.
   case Ready:(LoFormalExpr.LoFormalExpr.invalid_free body&&NutProof.ValueFlowCertificates.ValueFlowCertificates.value_dependencies_ready body table)in Run;last discriminate Run.
   cbn[propagate]. rewrite Ready. exact(IH _ _ _ _ Run).
Qed.
Definition run fields statements:=propagate statements(NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_tables fields).1.
Theorem run_total fields statements final_types:
 run fields statements=Some final_types ->
 exists final_values,NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow fields statements=Some(final_types,final_values).
Proof.
 unfold run,NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow.
 case Seed:(NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_tables fields)=>[table values]. move=>Shape.
 have[final_values Run]:=total statements table final_types Shape values.
 exists final_values. exact Run.
Qed.
Theorem run_projects fields statements final_types final_values:
 NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow fields statements=Some(final_types,final_values) ->
 run fields statements=Some final_types.
Proof.
 unfold run,NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow.
 case Seed:(NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_tables fields)=>[table values]. move=>Run.
 exact(projects statements table values final_types final_values Run).
Qed.
Theorem run_agrees fields statements choices phase path actual_types actual_store final_types final_values:
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts actual_types actual_store fields ->
 List.Forall(NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path actual_types actual_store)statements ->
 NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow fields statements=Some(final_types,final_values) ->
 NutProof.ValueFlowCertificates.ValueFlowCertificates.value_table_agrees final_types final_values actual_types actual_store.
Proof.
 move=>Facts Equations Run. unfold NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow in Run.
 have Initial:=NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_tables_agree fields actual_types actual_store Facts.
 case Seed:(NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_tables fields)=>[table values]in Run,Initial.
 exact(NutProof.ValueFlowCertificates.ValueFlowCertificates.propagated_values_agree statements choices phase path actual_types actual_store Equations table values final_types final_values Initial Run).
Qed.
Print Assumptions run_agrees.
Print Assumptions run_total.
Print Assumptions run_projects.
Print Assumptions total.
Print Assumptions projects.
End ValueFlowRunShape.
