From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring CheckerRoutes.
Module MemoryDataBypass.
Import CheckerRows.CheckerRows.
Record channel := Channel {
 path : route; empty_flag : VarOrder.T; report : VarOrder.T;
 incoming : VarOrder.T; ram : VarOrder.T; links : seq nat; mux_pos : nat }.
Definition sw := Channel route_store_width 10976%num 9042%num 10146%num 10975%num [::92365;92675] 91426.
Definition sa := Channel route_store_addr 10976%num 9044%num 10148%num 10978%num [::92363;92674] 91424.
Definition lw := Channel route_load_width 11046%num 9050%num 10154%num 11045%num [::92358;92671] 91342.
Definition la := Channel route_load_addr 11046%num 9052%num 10156%num 11048%num [::92356;92670] 91340.
Definition channels := [::sw;sa;lw;la].
Definition size_of ch := width (target (path ch)).
Definition valid table base idx ch :=
 chain table base idx (size_of ch) (incoming ch) (report ch) (links ch) &&
 (check_wire table base (incoming ch) (size_of ch) && check_wire table base (ram ch) (size_of ch)).
Definition body ch := @Emux VarOrder.T (@Eref VarOrder.T (empty_flag ch))
 (@Eref VarOrder.T (incoming ch)) (@Eref VarOrder.T (ram ch)).
Definition driver ch := @Snode VarOrder.T (left_source (path ch)) (body ch).
Lemma validated : all (valid S.table S.base regs) channels.
Proof. vm_compute. reflexivity. Qed.
Lemma routes_include : routes = take 75 routes ++ map path channels.
Proof. reflexivity. Qed.
Lemma locations : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) (map mux_pos channels) =
 map driver channels.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n := size lo_module_0_stmts in all (fun i => i < n) (map mux_pos channels).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table TE.vtyp.
Lemma present ch : List.In ch channels -> List.In (driver ch) lo_module_0_stmts.
Proof.
 move=> M. apply (selected_nth_member (@Sskip VarOrder.T) _ (map mux_pos channels)).
 - move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
 - rewrite locations. apply List.in_map. exact M.
Qed.
Section Runtime.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
(* The flow-through queue uses the live report on an empty cycle. No
   assumption about the contents of the unused RAM port is needed. *)
Theorem bypass ch : List.In ch channels ->
 is_zero (Store.acc (empty_flag ch) s) = false ->
 Store.acc (left_source (path ch)) s = C.fit (Fuint (size_of ch)) (Store.acc (report ch) s).
Proof.
 move=> M Empty.
 have /andP [Chain /andP [In Out]] := N.all_list_member _ _ _ _ validated M.
 have Src := path_value snap _ _ _ _ Chain.
 have [_ A] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ (present _ M)) Logic.eq_refl.
 unfold body in A.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
    !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in A.
 cbn [L.type_of_fexpr] in A.
 rewrite (wire snap _ _ In) (wire snap _ _ Out) Empty Src in A.
 rewrite ?Nat.max_id ?maxnn ?subnn ?zext0 in A.
   change (Store.acc (left_source (path ch)) s = C.fit (Fuint (size_of ch))
    (C.fit (Fuint (size_of ch)) (Store.acc (report ch) s))) in A.
   exact (Logic.eq_trans A (fitted_twice _ _)).
Qed.
Theorem checked_report ch : List.In ch channels ->
 is_zero (Store.acc (empty_flag ch) s) = false ->
 C.fit (Fuint (size_of ch)) (Store.acc (report ch) s) =
 C.fit (Fuint (size_of ch)) (Store.acc (right_source (path ch)) s) ->
 property (target (path ch)) choices phase states.
Proof.
 move=> M Empty Eq. apply (from_sources snap (path ch)).
 - rewrite routes_include. apply List.in_or_app. right. apply List.in_map. exact M.
 - move=> _. rewrite (bypass ch M Empty). unfold size_of in *. by rewrite fitted_twice.
Qed.
End Runtime.
End MemoryDataBypass.
