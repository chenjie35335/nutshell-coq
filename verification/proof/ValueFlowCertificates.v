From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import TypeFlowCertificates.
Module ValueFlowCertificates.
(* The table records exactly the values/types whose agreement has been proved.
   Unknown references are rejected by the certificate computation, never filled
   with a presumed zero or a type guessed from the desired result. *)
Definition value_table_agrees table calculated actual_types actual_store :=
 TypeFlowCertificates.type_table_agrees table actual_types /\
 forall identifier typ, TE.find identifier table = Some typ ->
 Store.acc identifier actual_store = Store.acc identifier calculated.
Definition value_dependencies_ready expression (table:TE.env) :=
 all (fun identifier => match TE.find identifier table with Some _ => true | None => false end)
 (LoCircuit.LoCircuit.refs expression).
Lemma value_ready_agreements expression table calculated actual_types actual_store :
 value_table_agrees table calculated actual_types actual_store ->
 value_dependencies_ready expression table = true ->
 LoFormalNodeEquations.LoFormalNodeEquations.agree_on (LoCircuit.LoCircuit.refs expression)
 (fun id => Store.acc id actual_store) (fun id => Store.acc id calculated) /\
 LoFormalNodeEquations.LoFormalNodeEquations.agree_on (LoCircuit.LoCircuit.refs expression)
 (fun id => TE.vtyp id actual_types) (fun id => TE.vtyp id table).
Proof.
 move=> [Types Values] Ready.
 have Both identifier : List.In identifier (LoCircuit.LoCircuit.refs expression) ->
 Store.acc identifier actual_store = Store.acc identifier calculated /\
 TE.vtyp identifier actual_types = TE.vtyp identifier table.
 { move=> Member.
   have Known := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member VarOrder.T _ _ identifier Ready Member.
   case Found: (TE.find identifier table) => [typ|] in Known; last discriminate.
   split; first exact (Values identifier typ Found).
   rewrite (TypeFlowCertificates.type_lookup_value _ _ _ Found). exact (Types identifier typ Found). }
 split; move=> identifier Member; [exact (proj1 (Both identifier Member))|exact (proj2 (Both identifier Member))].
Qed.
Lemma value_table_add_agrees table calculated actual_types actual_store sink typ word :
 value_table_agrees table calculated actual_types actual_store ->
 TE.vtyp sink actual_types = typ -> Store.acc sink actual_store = word ->
 value_table_agrees (TE.add sink typ table) (Store.upd sink word calculated) actual_types actual_store.
Proof.
 move=> [Types Values] SinkType SinkValue. split.
 - exact (TypeFlowCertificates.type_table_add_agrees table actual_types sink typ Types SinkType).
 - move=> identifier result Found. case Equal: (identifier == sink).
   + move/eqP: Equal => Equal. subst identifier.
     rewrite (Store.acc_upd_eq (eqxx sink)). exact SinkValue.
   + have Different : identifier != sink by rewrite Equal.
     have NotSame : ~ VM.SE.eq identifier sink by exact (negP Different).
     rewrite (TE.Lemmas.find_add_neq NotSame) in Found.
     rewrite (Store.acc_upd_neq Different). exact (Values identifier result Found).
Qed.
Definition actual_node_equation choices phase path actual_types actual_store (statement:fstmt VarOrder.T) :=
 match statement with Snode sink body =>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path actual_types actual_store sink body
 | _ => False end.
Lemma evaluated_node_agrees choices phase path actual_types actual_store table calculated sink body :
 value_table_agrees table calculated actual_types actual_store ->
 value_dependencies_ready body table = true -> LoFormalExpr.LoFormalExpr.invalid_free body = true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path actual_types actual_store sink body ->
 value_table_agrees (TE.add sink (LoFirrtl.type_of_fexpr body table) table)
 (Store.upd sink (LoCircuit.LoCircuit.fit (LoFirrtl.type_of_fexpr body table)
 (LoCircuit.LoCircuit.value body calculated table)) calculated) actual_types actual_store.
Proof.
 move=> Agree Ready Free [SinkType [word [Value SinkValue]]].
 have [Stores Types] := value_ready_agreements body table calculated actual_types actual_store Agree Ready.
 have Typ := LoFormalNodeEquations.LoFormalNodeEquations.expression_type_locality body actual_types table Types.
 have Val := LoFormalNodeEquations.LoFormalNodeEquations.expression_value_locality body choices phase path
 (LoFormalExpr.LoFormalExpr.NodeBody sink) [::] actual_store calculated actual_types table Stores Types.
 change (LoFormalExpr.LoFormalExpr.formal_value choices phase path (LoFormalExpr.LoFormalExpr.NodeBody sink) body actual_store actual_types =
 LoFormalExpr.LoFormalExpr.formal_value choices phase path (LoFormalExpr.LoFormalExpr.NodeBody sink) body calculated table) in Val.
 rewrite Val (LoFormalExpr.LoFormalExpr.invalid_free_value body choices phase path
 (LoFormalExpr.LoFormalExpr.NodeBody sink) calculated table Free) in Value.
 have Word := Some_inj Value.
 apply value_table_add_agrees; first exact Agree.
 - by rewrite SinkType Typ.
 - by rewrite SinkValue Typ -Word.
Qed.
Fixpoint propagate_node_values (statements:seq (fstmt VarOrder.T)) table calculated : option (TE.env*Store.t) :=
 match statements with
 | [::] => Some (table,calculated)
 | Snode sink body::rest =>
   if LoFormalExpr.LoFormalExpr.invalid_free body && value_dependencies_ready body table then
   let typ := LoFirrtl.type_of_fexpr body table in
   let word := LoCircuit.LoCircuit.fit typ (LoCircuit.LoCircuit.value body calculated table) in
   propagate_node_values rest (TE.add sink typ table) (Store.upd sink word calculated)
   else None
 | _ => None end.
Theorem propagated_values_agree statements choices phase path actual_types actual_store :
 List.Forall (actual_node_equation choices phase path actual_types actual_store) statements ->
 forall table calculated final_types final_values,
 value_table_agrees table calculated actual_types actual_store ->
 propagate_node_values statements table calculated = Some (final_types,final_values) ->
 value_table_agrees final_types final_values actual_types actual_store.
Proof.
 induction statements as [|head tail IH].
 - move=> _ table calculated final_types final_values Agree Run.
   have Equal := Some_inj Run. inversion Equal; subst. exact Agree.
 - move=> Equations table calculated final_types final_values Agree Run.
   inversion Equations as [|first rest Head Tail]; subst.
   destruct head as [|wire typ|reg|mem|inst|sink body|sink body|sink|condition yes no|clk en ret]; try discriminate.
   cbn [propagate_node_values] in Run.
   case Check: (LoFormalExpr.LoFormalExpr.invalid_free body && value_dependencies_ready body table) in Run; last discriminate.
   move/andP: Check => [Free Ready].
   eapply (IH Tail); [|exact Run]. eapply evaluated_node_agrees; eassumption.
Qed.
Definition frontier_facts actual_types actual_store (fields:seq (VarOrder.T*(fgtyp*bits))) :=
 List.Forall (fun field => TE.vtyp field.1 actual_types = field.2.1 /\ Store.acc field.1 actual_store = field.2.2) fields.
Fixpoint seed_tables (fields:seq (VarOrder.T*(fgtyp*bits))) table calculated :=
 match fields with [::] => (table,calculated) | (identifier,(typ,word))::rest =>
 seed_tables rest (TE.add identifier typ table) (Store.upd identifier word calculated) end.
Definition frontier_tables fields := seed_tables fields (TE.empty _) Store.empty.
Lemma seed_tables_agree fields actual_types actual_store :
 frontier_facts actual_types actual_store fields ->
 forall table calculated, value_table_agrees table calculated actual_types actual_store ->
 value_table_agrees (seed_tables fields table calculated).1 (seed_tables fields table calculated).2 actual_types actual_store.
Proof.
 induction fields as [|[identifier [typ word]] rest IH].
 - move=> _ table calculated Agree. exact Agree.
 - move=> Facts table calculated Agree. inversion Facts as [|first tail Head Tail]; subst.
   cbn [seed_tables]. apply (IH Tail). apply value_table_add_agrees; [exact Agree|exact (proj1 Head)|exact (proj2 Head)].
Qed.
Lemma frontier_tables_agree fields actual_types actual_store : frontier_facts actual_types actual_store fields ->
 value_table_agrees (frontier_tables fields).1 (frontier_tables fields).2 actual_types actual_store.
Proof.
 move=> Facts. apply seed_tables_agree; first exact Facts.
 split; [exact (TypeFlowCertificates.type_table_empty_agrees actual_types)|].
 move=> identifier typ Found. discriminate Found.
Qed.
Definition run_value_flow fields statements :=
 let '(table,values) := frontier_tables fields in propagate_node_values statements table values.
Definition check_value_target target expected (result:option (TE.env*Store.t)) :=
 match result with Some (table,values) =>
 match TE.find target table with Some _ => Store.acc target values == expected | None => false end
 | None => false end.
Theorem checked_value_target_sound fields statements target expected choices phase path actual_types actual_store :
 frontier_facts actual_types actual_store fields ->
 List.Forall (actual_node_equation choices phase path actual_types actual_store) statements ->
 check_value_target target expected (run_value_flow fields statements) = true ->
 Store.acc target actual_store = expected.
Proof.
 move=> Frontiers Equations Check.
 unfold run_value_flow in Check.
 case Seed: (frontier_tables fields) => [table values] in Check.
 case Run: (propagate_node_values statements table values) => [[final_types final_values]|] in Check; last discriminate.
 have Initial := frontier_tables_agree fields actual_types actual_store Frontiers.
 rewrite Seed in Initial. cbn in Initial.
 have [_ Agree] := propagated_values_agree statements choices phase path actual_types actual_store Equations
 table values final_types final_values Initial Run.
 cbn [check_value_target] in Check.
 case Found: (TE.find target final_types) => [typ|] in Check; last discriminate.
 move/eqP: Check => Check. rewrite (Agree target typ Found). exact Check.
Qed.
Print Assumptions evaluated_node_agrees.
Print Assumptions propagated_values_agree.
Print Assumptions checked_value_target_sound.
End ValueFlowCertificates.
