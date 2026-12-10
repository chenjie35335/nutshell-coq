From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoVerification.
From NutProof Require Import TypeFlowCertificates.
Module TypeFlowOnePass.
Lemma add_agreement table actual sink body :
 type_table_agrees table actual -> type_dependencies_ready body table=true ->
 type_table_agrees(TE.add sink(LoFirrtl.type_of_fexpr body table)table)(TE.add sink(LoFirrtl.type_of_fexpr body actual)actual).
Proof.
 move=>Agree Ready id typ Found.
 have SameType:=type_ready_local_value body table actual Agree Ready.
 case Same:(id==sink).
 - move/eqP:Same=>Same. subst id. rewrite TE.Lemmas.find_add_eq in Found;last reflexivity.
   have Equal:=Some_inj Found. rewrite(TE.vtyp_add_eq (eqxx sink)). by rewrite -SameType Equal.
 - have NotSame:id!=sink by rewrite Same. have Different:~VM.SE.eq id sink:=negP NotSame.
   rewrite(TE.Lemmas.find_add_neq Different)in Found.
   rewrite(TE.vtyp_add_neq NotSame). exact(Agree id typ Found).
Qed.
Theorem one_pass_agreement statements table final :
 propagate_node_types statements table=Some final -> forall actual,
 type_table_agrees table actual ->
 type_table_agrees final(LoVerification.LoVerification.node_types statements actual).
Proof.
 revert table final. induction statements as[|st rest IH];intros table final Run actual Agree.
 - injection Run as Equal. subst final. exact Agree.
 - destruct st;try discriminate Run. cbn[propagate_node_types]in Run.
   case Ready:(type_dependencies_ready f table)in Run;last discriminate.
   change(type_table_agrees final(LoVerification.LoVerification.node_types rest(TE.add s(LoFirrtl.type_of_fexpr f actual)actual))).
   apply(IH _ _ Run). exact(add_agreement table actual s f Agree Ready).
Qed.
Theorem checked_one_pass statements targets typ id actual :
 check_type_targets targets typ(propagate_node_types statements(TE.empty fgtyp))=true ->
 List.In id targets -> TE.vtyp id(LoVerification.LoVerification.node_types statements actual)=typ.
Proof.
 intros Check Member.
 case Run:(propagate_node_types statements(TE.empty fgtyp))=>[table|]in Check;last discriminate.
 have Agree: type_table_agrees(TE.empty fgtyp)actual.
 { intros key value Found. discriminate Found. }
 have Final:=one_pass_agreement _ _ _ Run actual Agree.
 have Known:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 case Found:(TE.find id table)=>[actual_type|]in Known;last discriminate.
 move/eqP:Known=>Known. subst actual_type. exact(Final id typ Found).
Qed.
Print Assumptions checked_one_pass.
End TypeFlowOnePass.
