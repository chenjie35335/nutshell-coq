From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import UpdatedStatic CheckerSnapshot CSRZero PCRegisterCapture.
Module ReferenceEventValid.
Module S := CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportCircuit.
Definition positions := [::85631;85632].
Definition statements := [::lo_module_0_stmt_85631;lo_module_0_stmt_85632].
Lemma listed : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounded : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending TE.vtyp.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -listed. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
 move=> i InList. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounded InList).
Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation store := (C.current_values state).
Theorem valid_from_commit :
 Store.acc 13846%num store = [:: ~~ is_zero (Store.acc 13534%num store)].
Proof.
 have FalseEq := S.nodes snap _ _ (member lo_module_0_stmt_85631 ltac:(by left)).
 have [FalseType FalseValue] := CSRZero.CSRZero.node _ _ _ _ _ _ _ FalseEq Logic.eq_refl.
 change (TE.vtyp 19150%num te = Fuint 1) in FalseType.
 change (Store.acc 19150%num store = [::false]) in FalseValue.
 have ValidEq := S.nodes snap _ _ (member lo_module_0_stmt_85632 ltac:(right;by left)).
 have [_ Value] := CSRZero.CSRZero.node _ _ _ _ _ _ _ ValidEq Logic.eq_refl.
 rewrite PCRegisterCapture.PCRegisterCapture.value_mux in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite FalseType !PCRegisterCapture.PCRegisterCapture.value_ref in Value.
 rewrite FalseValue in Value.
 destruct (is_zero (Store.acc 13534%num store)); exact Value.
Qed.
End Current.
Print Assumptions valid_from_commit.
End ReferenceEventValid.
