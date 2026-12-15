From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
Module TFN := LoFormalNodeEquations.LoFormalNodeEquations.


(* These dependencies follow type_of_fexpr, not value evaluation. In
   particular comparison, extract/head, and reductions do not inspect payload
   types; mux and validif ignore the condition type; Bdiv/Bdshr use only left. *)
Fixpoint type_dependencies (expression : fexpr VarOrder.T) : seq VarOrder.T :=
 match expression with
 | Econst _ _ => [::] | Eref identifier => [::identifier]
 | Ecast cast operand => match cast with AsClock | AsAsync => [::] | _ => type_dependencies operand end
 | Eprim_unop operation operand => match operation with
   | Uandr | Uorr | Uxorr | Uextr _ _ | Uhead _ => [::]
   | _ => type_dependencies operand end
 | Eprim_binop operation lhs rhs => match operation with
   | Bcomp _ => [::]
   | Bdiv | Bdshr => type_dependencies lhs
   | _ => type_dependencies lhs ++ type_dependencies rhs end
 | Emux _ lhs rhs => type_dependencies lhs ++ type_dependencies rhs
 | Evalidif _ payload => type_dependencies payload end.
Definition type_dependency_agreement keys first second :=
 forall identifier, List.In identifier keys -> TE.vtyp identifier first = TE.vtyp identifier second.
Lemma type_agreement_left left right first second :
 type_dependency_agreement (left ++ right) first second -> type_dependency_agreement left first second.
Proof. move=> Agree identifier Member. apply Agree. apply List.in_or_app. left. exact Member. Qed.
Lemma type_agreement_right left right first second :
 type_dependency_agreement (left ++ right) first second -> type_dependency_agreement right first second.
Proof. move=> Agree identifier Member. apply Agree. apply List.in_or_app. right. exact Member. Qed.
Theorem type_dependencies_local expression first second :
 type_dependency_agreement (type_dependencies expression) first second ->
 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr expression first = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr expression second.
Proof.
 induction expression as [typ word|cast operand IH|operation operand IH|
 operation left LeftIH right RightIH|condition CondIH left LeftIH right RightIH|
 condition CondIH payload PayloadIH|identifier].
 - reflexivity.
 - destruct cast; cbn [type_dependencies firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]; move=> Agree;
   try reflexivity; rewrite (IH Agree); reflexivity.
 - destruct operation; cbn [type_dependencies firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]; move=> Agree;
   try reflexivity; rewrite (IH Agree); reflexivity.
 - destruct operation; cbn [type_dependencies firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]; move=> Agree;
   try reflexivity;
   first [rewrite (LeftIH Agree); reflexivity |
    rewrite (LeftIH (type_agreement_left _ _ _ _ Agree))
    (RightIH (type_agreement_right _ _ _ _ Agree)); reflexivity].
 - cbn [type_dependencies firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]. move=> Agree.
   rewrite (LeftIH (type_agreement_left _ _ _ _ Agree))
   (RightIH (type_agreement_right _ _ _ _ Agree)). reflexivity.
 - cbn [type_dependencies firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]. exact PayloadIH.
 - move=> Agree. exact (Agree identifier (or_introl Logic.eq_refl)).
Qed.

Definition type_table_agrees (table actual : TE.env) :=
 forall identifier typ, TE.find identifier table = Some typ -> TE.vtyp identifier actual = typ.
Definition type_dependencies_ready expression (table : TE.env) :=
 all (fun identifier => match TE.find identifier table with Some _ => true | None => false end)
 (type_dependencies expression).
Lemma type_lookup_value identifier table typ : TE.find identifier table = Some typ -> TE.vtyp identifier table = typ.
Proof. unfold TE.vtyp. move=> Found. rewrite Found. reflexivity. Qed.
Lemma type_table_add_agrees table actual sink typ :
 type_table_agrees table actual -> TE.vtyp sink actual = typ -> type_table_agrees (TE.add sink typ table) actual.
Proof.
 move=> Agree Value identifier result Found.
 case Equal: (identifier == sink).
 - move/eqP: Equal => Equal. subst identifier.
   rewrite TE.Lemmas.find_add_eq in Found; last reflexivity.
   rewrite <- (Some_inj Found). exact Value.
 - have Different : ~ VM.SE.eq identifier sink.
   { have NotSame : identifier != sink by rewrite Equal. exact (negP NotSame). }
   rewrite (TE.Lemmas.find_add_neq Different) in Found.
   exact (Agree identifier result Found).
Qed.
Lemma type_ready_local_value expression table actual :
 type_table_agrees table actual -> type_dependencies_ready expression table = true ->
 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr expression table = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr expression actual.
Proof.
 move=> Agree Ready. apply type_dependencies_local. move=> identifier Member.
 have Known := TFN.all_list_member VarOrder.T _ _ identifier Ready Member.
 case Found: (TE.find identifier table) => [typ|] in Known; last discriminate.
 rewrite (type_lookup_value _ _ _ Found). symmetry. exact (Agree identifier typ Found).
Qed.
Definition type_node_equation actual (statement : fstmt VarOrder.T) :=
 match statement with Snode sink body => TE.vtyp sink actual = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body actual | _ => False end.
Fixpoint propagate_node_types (statements : seq (fstmt VarOrder.T)) table : option TE.env :=
 match statements with
 | [::] => Some table
 | Snode sink body :: rest => if type_dependencies_ready body table then
   propagate_node_types rest (TE.add sink (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body table) table) else None
 | _ => None end.
Theorem propagated_types_agree statements actual :
 List.Forall (type_node_equation actual) statements ->
 forall table final, type_table_agrees table actual -> propagate_node_types statements table = Some final ->
 type_table_agrees final actual.
Proof.
 induction statements as [|head tail IH].
 - move=> _ table final Agree Run. have Equal := Some_inj Run. subst final. exact Agree.
 - move=> Equations table final Agree Run.
   inversion Equations as [|first rest Head Tail]; subst.
   destruct head; try discriminate.
   cbn [propagate_node_types] in Run.
   case Ready: (type_dependencies_ready f table) in Run; last discriminate.
   eapply (IH Tail); [|exact Run].
   apply type_table_add_agrees; [exact Agree|].
   change (TE.vtyp s actual = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr f actual) in Head.
   rewrite <- (type_ready_local_value f table actual Agree Ready) in Head. exact Head.
Qed.
Definition frontier_type_facts actual fields :=
 List.Forall (fun field : VarOrder.T * fgtyp => TE.vtyp field.1 actual = field.2) fields.
Definition frontier_type_table (fields : seq (VarOrder.T * fgtyp)) : TE.env :=
 List.fold_left (fun table field => TE.add field.1 field.2 table) fields (TE.empty _).
Lemma type_table_empty_agrees actual : type_table_agrees (TE.empty _) actual.
Proof. move=> identifier typ Found. discriminate Found. Qed.
Lemma frontier_type_fold_agrees actual fields :
 frontier_type_facts actual fields -> forall initial, type_table_agrees initial actual ->
 type_table_agrees (List.fold_left (fun table field => TE.add field.1 field.2 table) fields initial) actual.
Proof.
 induction fields as [|[identifier typ] rest IH]; [intros _ initial Agree; exact Agree|].
 move=> Facts initial Agree. inversion Facts as [|first tail Head Tail]; subst.
 apply (IH Tail). apply type_table_add_agrees; [exact Agree|exact Head].
Qed.
Lemma frontier_type_table_agrees actual fields :
 frontier_type_facts actual fields -> type_table_agrees (frontier_type_table fields) actual.
Proof. move=> Facts. apply frontier_type_fold_agrees; [exact Facts|exact (type_table_empty_agrees actual)]. Qed.
Definition check_type_targets targets (expected : fgtyp) (result : option TE.env) :=
 match result with
 | Some table => all (fun identifier => match TE.find identifier table with
   | Some typ => typ == expected | None => false end) targets
 | None => false end.
Theorem checked_type_targets_sound fields statements targets expected actual :
 frontier_type_facts actual fields -> List.Forall (type_node_equation actual) statements ->
 check_type_targets targets expected (propagate_node_types statements (frontier_type_table fields)) = true ->
 forall identifier, List.In identifier targets -> TE.vtyp identifier actual = expected.
Proof.
 move=> Frontiers Equations Check identifier Member.
 case Run: (propagate_node_types statements (frontier_type_table fields)) => [table|] in Check; last discriminate.
 have Agree := propagated_types_agree statements actual Equations _ _ (frontier_type_table_agrees actual fields Frontiers) Run.
 have Typed := TFN.all_list_member VarOrder.T _ _ identifier Check Member.
 case Found: (TE.find identifier table) => [typ|] in Typed; last discriminate.
 move/eqP: Typed => Typed. rewrite <- Typed. exact (Agree identifier typ Found).
Qed.
Theorem formal_node_equations_give_type_equations choices phase path actual store statements :
 List.Forall (fun statement => match statement with
 | Snode sink body => TFN.final_node_equation choices phase path actual store sink body | _ => False end) statements ->
 List.Forall (type_node_equation actual) statements.
Proof.
 apply List.Forall_impl. move=> statement Equation. destruct statement; try contradiction. exact (proj1 Equation).
Qed.
Print Assumptions type_dependencies_local.
Print Assumptions checked_type_targets_sound.
Print Assumptions formal_node_equations_give_type_equations.
