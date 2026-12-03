From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations LoFormalCircuit.
From NutProof Require Import NutCoreModel LoInputKeys.
Module IC := LoCircuit.LoCircuit.
Module IF := LoFormalExpr.LoFormalExpr.
Module IN := LoFormalNodeEquations.LoFormalNodeEquations.
Module IL := LoFirrtl.

(* This is a local countermodel of the actual TLB read-report Snode equations. It is not
   asserted to be a globally reachable full-NutCore execution. *)
Definition tlb_read_cone : seq IC.stmt := [::lo_module_0_stmt_59704;lo_module_0_stmt_59734;lo_module_0_stmt_59735;lo_module_0_stmt_59736;lo_module_0_stmt_59910;lo_module_0_stmt_60051;lo_module_0_stmt_60052;lo_module_0_stmt_60087;lo_module_0_stmt_60103;lo_module_0_stmt_60120;lo_module_0_stmt_60580].
Definition tlb_read_positions : seq nat := [::59704;59734;59735;59736;59910;60051;60052;60087;60103;60120;60580].
Lemma tlb_read_actual_ast : map (fun n => nth (@Sskip VarOrder.T) lo_module_0_stmts n) tlb_read_positions = tlb_read_cone.
Proof. vm_compute. reflexivity. Qed.
Definition tlb_read_frontier : seq (VarOrder.T * (fgtyp * bits)) := [::((4298%num), (Fuint 3, [::false;false;true]));((3644%num), (Fuint 1, [::true]));((3607%num), (Fuint 1, [::true]));((3623%num), (Fuint 1, [::false]));((3624%num), (Fclock, [::true]));((4227%num), (Fuint 1, [::false]));((4281%num), (Fuint 1, [::false]))].
Definition tlb_read_initial_store : Store.t := List.fold_left (fun store item => Store.upd item.1 item.2.2 store) tlb_read_frontier Store.empty.
Definition tlb_read_initial_types : TE.env := List.fold_left (fun te item => TE.add item.1 item.2.1 te) tlb_read_frontier (TE.empty _).
Definition tlb_read_node_step (acc : Store.t * TE.env) (st : IC.stmt) : Store.t * TE.env :=
 match st with
 | Snode sink body =>
   let typ := IL.type_of_fexpr body acc.2 in
   (Store.upd sink (IC.fit typ (IC.value body acc.1 acc.2)) acc.1, TE.add sink typ acc.2)
 | _ => acc end.
Definition tlb_read_counter := List.fold_left tlb_read_node_step tlb_read_cone (tlb_read_initial_store,tlb_read_initial_types).
Definition tlb_read_counter_store := tlb_read_counter.1.
Definition tlb_read_counter_types := tlb_read_counter.2.
Definition tlb_read_driver_check (st : IC.stmt) : bool :=
 match st with
 | Snode sink body =>
 (TE.vtyp sink tlb_read_counter_types == IL.type_of_fexpr body tlb_read_counter_types) &&
 (Store.acc sink tlb_read_counter_store == IC.fit (IL.type_of_fexpr body tlb_read_counter_types)
  (IC.value body tlb_read_counter_store tlb_read_counter_types)) && IF.invalid_free body
 | _ => false end.
Lemma tlb_read_counter_driver_certificate : all tlb_read_driver_check tlb_read_cone = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque tlb_read_counter_store tlb_read_counter_types.
Lemma tlb_read_checked_equation choices phase path st :
 tlb_read_driver_check st = true ->
 match st with
 | Snode sink body => IN.final_node_equation choices phase path tlb_read_counter_types tlb_read_counter_store sink body
 | _ => False end.
Proof.
 destruct st; [discriminate|discriminate|discriminate|discriminate|discriminate|idtac|discriminate|discriminate|discriminate|discriminate].
 unfold tlb_read_driver_check.
 move/andP => [/andP [/eqP Typ /eqP Value] Free].
 split; [exact Typ|]. exists (IC.value f tlb_read_counter_store tlb_read_counter_types).
 split; [exact (IF.invalid_free_value f choices phase path (IF.NodeBody s) tlb_read_counter_store tlb_read_counter_types Free)|exact Value].
Qed.

Theorem tlb_read_counter_satisfies_every_actual_node_equation choices phase path :
 List.Forall (fun st => match st with
 | Snode sink body => IN.final_node_equation choices phase path tlb_read_counter_types tlb_read_counter_store sink body
 | _ => False end) tlb_read_cone.
Proof.
 apply List.Forall_forall. move=> st Member.
 apply tlb_read_checked_equation.
 exact (input_all_member _ _ tlb_read_counter_driver_certificate st Member).
Qed.

Local Transparent tlb_read_counter_store tlb_read_counter_types.
Module TR := LoFormalCircuit.LoFormalCircuit.
Definition tlb_read_register_drivers : seq IC.stmt :=
 [::lo_module_0_stmt_60766;lo_module_0_stmt_60767].
Definition tlb_read_register_declarations : seq IC.stmt :=
 [::lo_module_0_stmt_59911;lo_module_0_stmt_59912].
Definition tlb_read_register_ids : seq VarOrder.T := [::4227%num;4281%num].
Definition tlb_read_known := map fst (TE.elements tlb_read_counter_types).
Definition tlb_read_expected_next := Store.upd (4281%num) [::false] (Store.upd (4227%num) [::true] Store.empty).

(* At s_wait_resp with an accepted response, the exact generated RegNext
   drivers set the assertion's enable register to true and its valid register
   to false. This is a local transition contract, not a full-core trace. *)
Theorem tlb_read_wait_response_register_transition choices phase path :
 TR.register_drives choices phase path tlb_read_register_drivers tlb_read_register_ids
 tlb_read_known tlb_read_counter_store tlb_read_counter_types Store.empty = Some tlb_read_expected_next.
Proof. vm_compute. reflexivity. Qed.
Definition tlb_read_expected_fitted := Store.upd (4281%num) [::false] (Store.upd (4227%num) [::true] tlb_read_expected_next).
Theorem tlb_read_wait_response_register_fit choices phase path :
 TR.reset_and_fit choices phase path tlb_read_register_declarations tlb_read_known
 tlb_read_counter_store tlb_read_counter_types tlb_read_expected_next = Some tlb_read_expected_fitted.
Proof. vm_compute. reflexivity. Qed.
Theorem tlb_read_wait_response_next_values :
 Store.acc (4227%num) tlb_read_expected_fitted = [::true] /\
 Store.acc (4281%num) tlb_read_expected_fitted = [::false].
Proof. split; vm_compute; reflexivity. Qed.
Example tlb_read_actual_ready_connection :
 lo_module_0_stmt_60736 = @Sfcnct VarOrder.T (3644%num) (@Econst VarOrder.T (Fuint 1) [::true]).
Proof. reflexivity. Qed.
Print Assumptions tlb_read_actual_ast.
Print Assumptions tlb_read_counter_satisfies_every_actual_node_equation.
Print Assumptions tlb_read_wait_response_register_transition.
Print Assumptions tlb_read_wait_response_register_fit.
Print Assumptions tlb_read_wait_response_next_values.
Definition tlb_read_after_checker : Store.t * TE.env :=
 List.fold_left tlb_read_node_step
 [::lo_module_0_stmt_59913;lo_module_0_stmt_59914;lo_module_0_stmt_59915]
 (Store.upd (3623%num) [::false] tlb_read_expected_fitted, tlb_read_counter_types).
Theorem tlb_read_after_wait_response_checker_fails choices phase path :
 IF.formal_value choices phase path (IF.PropertyEnable 2) lo_assert_2_enable
 tlb_read_after_checker.1 tlb_read_after_checker.2 = Some [::true] /\
 IF.formal_value choices phase path (IF.PropertyPredicate 2) lo_assert_2_predicate
 tlb_read_after_checker.1 tlb_read_after_checker.2 = Some [::false].
Proof. split; vm_compute; reflexivity. Qed.
Print Assumptions tlb_read_after_wait_response_checker_fails.

Definition tlb_read_correct_phase : Store.t * TE.env :=
 List.fold_left tlb_read_node_step tlb_read_cone
 (Store.upd (4298%num) [::false;true;false] tlb_read_initial_store, tlb_read_initial_types).
Theorem tlb_read_accepting_read_phase_register_transition choices phase path :
 TR.register_drives choices phase path tlb_read_register_drivers tlb_read_register_ids
 tlb_read_known tlb_read_correct_phase.1 tlb_read_correct_phase.2 Store.empty =
 Some (Store.upd (4281%num) [::true] (Store.upd (4227%num) [::true] Store.empty)).
Proof. vm_compute. reflexivity. Qed.
Print Assumptions tlb_read_accepting_read_phase_register_transition.
