From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import TypeFlowCertificates.
Module TypeFlowCheckedFieldsSound.
Definition check_fields(fields:seq(VarOrder.T*fgtyp))(result:option TE.env):bool:=
 match result with Some table=>all(fun f=>TE.find f.1 table==Some f.2)fields|None=>false end.
Theorem sound frontier nodes fields actual:
 frontier_type_facts actual frontier ->List.Forall(type_node_equation actual)nodes ->
 check_fields fields(propagate_node_types nodes(frontier_type_table frontier))=true ->
 forall id typ,List.In(id,typ)fields ->TE.vtyp id actual=typ.
Proof.
 move=>Front Equations Check id typ Member. unfold check_fields in Check.
 case Run:(propagate_node_types nodes(frontier_type_table frontier))=>[table|]in Check;last discriminate Check.
 have Agree:=propagated_types_agree nodes actual Equations _ _(frontier_type_table_agrees actual frontier Front)Run.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(Agree id typ Found).
Qed.
End TypeFlowCheckedFieldsSound.
Print Assumptions TypeFlowCheckedFieldsSound.sound.
