From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates.
Module RFJointFixedCone.
Import ValueFlowCertificates.ValueFlowCertificates.
Definition found target (result:option (TE.env*Store.t)) :=
 match result with Some (env,_) =>
 match TE.find target env with Some _ => true | None => false end
 | None => false end.
Definition ready target fields nodes :=
 found target (propagate_node_values nodes (frontier_tables fields).1 Store.empty).
Lemma invariant target nodes table left right :
 found target (propagate_node_values nodes table left)=
 found target (propagate_node_values nodes table right).
Proof.
 elim:nodes table left right=> [|st nodes IH] t x y;first reflexivity.
 destruct st;try reflexivity.
 cbn [propagate_node_values]. case:(_ && _);last reflexivity. exact (IH _ _ _).
Qed.
Definition value target fields nodes:=
 if run_value_flow fields nodes is Some (_,values) then Store.acc target values else [::].
Lemma sound target fields nodes choices phase path te s :
 frontier_facts te s fields ->
 List.Forall (actual_node_equation choices phase path te s) nodes ->
 ready target fields nodes -> Store.acc target s=value target fields nodes.
Proof.
 move=> Front Eq Ready.
 apply (checked_value_target_sound fields nodes _ _ choices phase path te s Front Eq).
 unfold value,ready,run_value_flow in Ready |- *.
 case:(frontier_tables fields)=> [table values] in Ready |- *.
 cbn [fst] in Ready.
 rewrite (invariant target nodes table Store.empty values) in Ready.
 case:(propagate_node_values nodes table values)=>[[t x]|] in Ready |- *;last discriminate.
 cbn [check_value_target found] in Ready |- *.
 case:(TE.find target t)=>[typ|] in Ready |- *;last discriminate.
 exact (eqxx _).
Qed.
Print Assumptions sound.
End RFJointFixedCone.
