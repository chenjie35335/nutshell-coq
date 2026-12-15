From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import TypeFlowCertificates.
Module InvalidPayloadTypeLocality.



(* Type-only transport. Neither a canonical table's correctness nor a runtime
   state is assumed implicitly: reference agreement is a stated obligation. *)
Lemma explicit_payloads_local expression : forall before after,
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.agree_on (firrtl.LoCircuit.LoCircuit.refs expression) (fun v => TE.vtyp v before) (fun v => TE.vtyp v after) ->
 firrtl.LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types expression before =
 firrtl.LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types expression after.
Proof.
 induction expression as [t word|op expression IH|op expression IH|
   op left IHleft right IHright|condition IHcondition left IHleft right IHright|
   condition IHcondition payload IHpayload|identifier];
   intros before after Agreement; cbn in *; try reflexivity.
 - exact (IH before after Agreement).
 - exact (IH before after Agreement).
 - destruct (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.agree_on_app _ _ _ _ _ Agreement) as [Left Right].
   rewrite (IHleft _ _ Left) (IHright _ _ Right). reflexivity.
 - destruct (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.agree_on_app _ _ _ _ _ Agreement) as [Condition Tail].
   destruct (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.agree_on_app _ _ _ _ _ Tail) as [Left Right].
   rewrite (IHcondition _ _ Condition) (IHleft _ _ Left) (IHright _ _ Right).
   reflexivity.
 - destruct (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.agree_on_app _ _ _ _ _ Agreement) as [Condition Payload].
   rewrite (IHcondition _ _ Condition) (IHpayload _ _ Payload).
   rewrite (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.expression_type_locality payload before after Payload). reflexivity.
Qed.
Definition references_typed expression (table : TE.env) :=
 all (fun identifier => match TE.find identifier table with Some _ => true | None => false end)
   (firrtl.LoCircuit.LoCircuit.refs expression).
Lemma ready_reference_agreement expression table actual :
 type_table_agrees table actual -> references_typed expression table = true ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.agree_on (firrtl.LoCircuit.LoCircuit.refs expression) (fun v => TE.vtyp v actual) (fun v => TE.vtyp v table).
Proof.
 intros Agree Ready identifier Member. unfold references_typed in Ready.
 pose proof (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member VarOrder.T _ _ identifier Ready Member) as Known.
 cbn in Known. destruct (TE.find identifier table) as [typ|] eqn:Found; [|discriminate].
 rewrite (type_lookup_value _ _ _ Found). exact (Agree identifier typ Found).
Qed.
Theorem checked_table_explicit_payloads expression table actual :
 type_table_agrees table actual -> references_typed expression table = true ->
 firrtl.LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types expression table = true ->
 firrtl.LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types expression actual = true.
Proof.
 intros Agree Ready Checked.
 rewrite (explicit_payloads_local expression actual table
   (ready_reference_agreement expression table actual Agree Ready)). exact Checked.
Qed.
Theorem checked_table_expression_type expression table actual :
 type_table_agrees table actual -> references_typed expression table = true ->
 LoFirrtl.type_of_fexpr expression actual = LoFirrtl.type_of_fexpr expression table.
Proof.
 intros Agree Ready. apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.expression_type_locality.
 exact (ready_reference_agreement expression table actual Agree Ready).
Qed.
Print Assumptions checked_table_explicit_payloads.
Print Assumptions checked_table_expression_type.
End InvalidPayloadTypeLocality.
