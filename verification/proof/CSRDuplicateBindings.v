From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalVerification LoVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
Module CSRDuplicateBindings.
Module C := LoCircuit.LoCircuit.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Definition positions := [::55538;55539;55540;55554;55555;55556;55558;55559;55560;55602;55603;55604;55606;55607;55608;55610;55611;55612].
Definition statements : seq C.stmt := [::lo_module_0_stmt_55538;lo_module_0_stmt_55539;lo_module_0_stmt_55540;lo_module_0_stmt_55554;lo_module_0_stmt_55555;lo_module_0_stmt_55556;lo_module_0_stmt_55558;lo_module_0_stmt_55559;lo_module_0_stmt_55560;lo_module_0_stmt_55602;lo_module_0_stmt_55603;lo_module_0_stmt_55604;lo_module_0_stmt_55606;lo_module_0_stmt_55607;lo_module_0_stmt_55608;lo_module_0_stmt_55610;lo_module_0_stmt_55611;lo_module_0_stmt_55612].
Lemma actual_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n => n < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ready_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in C.reg_ids lo_module_0_stmts)
 | _ => true end) statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -actual_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (N.all_list_member _ _ _ _ bounds Member).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma pending st : List.In st statements -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold C.pending. apply List.filter_In. split; first exact (member _ Member).
 exact (N.all_list_member _ _ _ _ ready_filter Member).
Qed.
Print Assumptions pending.
End CSRDuplicateBindings.
