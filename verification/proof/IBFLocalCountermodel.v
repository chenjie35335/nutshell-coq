From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoInputKeys.
Module IC := LoCircuit.LoCircuit.
Module IF := LoFormalExpr.LoFormalExpr.
Module IN := LoFormalNodeEquations.LoFormalNodeEquations.
Module IL := LoFirrtl.

(* This is a local countermodel of the actual IBF Snode equations. It is not
   asserted to be a globally reachable full-NutCore execution. *)
Definition ibf101_cone : seq IC.stmt := [::lo_module_0_stmt_9705;lo_module_0_stmt_9706;lo_module_0_stmt_9707;lo_module_0_stmt_9708;lo_module_0_stmt_9709;lo_module_0_stmt_9711;lo_module_0_stmt_9712;lo_module_0_stmt_9713;lo_module_0_stmt_9715;lo_module_0_stmt_9716;lo_module_0_stmt_9717;lo_module_0_stmt_9718;lo_module_0_stmt_9719;lo_module_0_stmt_9720;lo_module_0_stmt_9721;lo_module_0_stmt_9722;lo_module_0_stmt_9723;lo_module_0_stmt_9724;lo_module_0_stmt_9725;lo_module_0_stmt_9726;lo_module_0_stmt_9727;lo_module_0_stmt_9728;lo_module_0_stmt_9729;lo_module_0_stmt_9730;lo_module_0_stmt_9731;lo_module_0_stmt_9732;lo_module_0_stmt_9733;lo_module_0_stmt_9734;lo_module_0_stmt_9735;lo_module_0_stmt_9773;lo_module_0_stmt_9774;lo_module_0_stmt_9775;lo_module_0_stmt_9776;lo_module_0_stmt_9777;lo_module_0_stmt_9778;lo_module_0_stmt_9784;lo_module_0_stmt_9785;lo_module_0_stmt_9786;lo_module_0_stmt_9787;lo_module_0_stmt_9788;lo_module_0_stmt_9789;lo_module_0_stmt_9790;lo_module_0_stmt_9791;lo_module_0_stmt_9801;lo_module_0_stmt_9802;lo_module_0_stmt_9803].
Definition ibf101_positions : seq nat := [::9705;9706;9707;9708;9709;9711;9712;9713;9715;9716;9717;9718;9719;9720;9721;9722;9723;9724;9725;9726;9727;9728;9729;9730;9731;9732;9733;9734;9735;9773;9774;9775;9776;9777;9778;9784;9785;9786;9787;9788;9789;9790;9791;9801;9802;9803].
Lemma ibf101_actual_ast : map (fun n => nth (@Sskip VarOrder.T) lo_module_0_stmts n) ibf101_positions = ibf101_cone.
Proof. vm_compute. reflexivity. Qed.
Definition ibf101_frontier : seq (VarOrder.T * (fgtyp * bits)) := [::((46500%num), (Fuint 4, [::false;true;false;false]));((46566%num), (Fuint 39, [::false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]));((46568%num), (Fuint 64, [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false]));((46570%num), (Fuint 1, [::true]));((46571%num), (Fuint 1, [::false]));((51284%num), (Fuint 16, [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]));((51292%num), (Fuint 3, [::false;false;false]));((51294%num), (Fuint 2, [::false;false]))].
Definition ibf101_initial_store : Store.t := List.fold_left (fun store item => Store.upd item.1 item.2.2 store) ibf101_frontier Store.empty.
Definition ibf101_initial_types : TE.env := List.fold_left (fun te item => TE.add item.1 item.2.1 te) ibf101_frontier (TE.empty _).
Definition ibf101_node_step (acc : Store.t * TE.env) (st : IC.stmt) : Store.t * TE.env :=
 match st with
 | Snode sink body =>
   let typ := IL.type_of_fexpr body acc.2 in
   (Store.upd sink (IC.fit typ (IC.value body acc.1 acc.2)) acc.1, TE.add sink typ acc.2)
 | _ => acc end.
Definition ibf101_counter := List.fold_left ibf101_node_step ibf101_cone (ibf101_initial_store,ibf101_initial_types).
Definition ibf101_counter_store := ibf101_counter.1.
Definition ibf101_counter_types := ibf101_counter.2.
Definition ibf101_driver_check (st : IC.stmt) : bool :=
 match st with
 | Snode sink body =>
 (TE.vtyp sink ibf101_counter_types == IL.type_of_fexpr body ibf101_counter_types) &&
 (Store.acc sink ibf101_counter_store == IC.fit (IL.type_of_fexpr body ibf101_counter_types)
  (IC.value body ibf101_counter_store ibf101_counter_types)) && IF.invalid_free body
 | _ => false end.
Lemma ibf101_counter_driver_certificate : all ibf101_driver_check ibf101_cone = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque ibf101_counter_store ibf101_counter_types.
Lemma ibf101_checked_equation choices phase path st :
 ibf101_driver_check st = true ->
 match st with
 | Snode sink body => IN.final_node_equation choices phase path ibf101_counter_types ibf101_counter_store sink body
 | _ => False end.
Proof.
 destruct st; [discriminate|discriminate|discriminate|discriminate|discriminate|idtac|discriminate|discriminate|discriminate|discriminate].
 unfold ibf101_driver_check.
 move/andP => [/andP [/eqP Typ /eqP Value] Free].
 split; [exact Typ|]. exists (IC.value f ibf101_counter_store ibf101_counter_types).
 split; [exact (IF.invalid_free_value f choices phase path (IF.NodeBody s) ibf101_counter_store ibf101_counter_types Free)|exact Value].
Qed.

Theorem ibf101_counter_satisfies_every_actual_node_equation choices phase path :
 List.Forall (fun st => match st with
 | Snode sink body => IN.final_node_equation choices phase path ibf101_counter_types ibf101_counter_store sink body
 | _ => False end) ibf101_cone.
Proof.
 apply List.Forall_forall. move=> st Member.
 apply ibf101_checked_equation.
 exact (input_all_member _ _ ibf101_counter_driver_certificate st Member).
Qed.

Local Transparent ibf101_counter_store ibf101_counter_types.
Theorem ibf101_counter_has_true_enable_false_predicate choices phase path :
 IF.formal_value choices phase path (IF.PropertyEnable 101) lo_assert_101_enable ibf101_counter_store ibf101_counter_types = Some [::true] /\
 IF.formal_value choices phase path (IF.PropertyPredicate 101) lo_assert_101_predicate ibf101_counter_store ibf101_counter_types = Some [::false].
Proof. split; vm_compute; reflexivity. Qed.

Print Assumptions ibf101_actual_ast.
Print Assumptions ibf101_counter_satisfies_every_actual_node_equation.
Print Assumptions ibf101_counter_has_true_enable_false_predicate.
