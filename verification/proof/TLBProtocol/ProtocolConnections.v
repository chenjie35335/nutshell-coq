From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
Module ProtocolConnections.
Definition positions : seq nat := [::60731;58693].
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_60731;lo_module_0_stmt_58693].
Lemma actual_statements :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_in_range : all (fun i => i < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma bounded_nth_member (A : Type) (fallback : A) xs index :
 index < size xs -> List.In (nth fallback xs index) xs.
Proof.
 elim: xs index => [|head tail IH] [|index] //= Bound; first by left.
 right. exact (IH index Bound).
Qed.
Lemma statement_member st :
 List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- actual_statements. intro Member.
 apply List.in_map_iff in Member. destruct Member as [index [Equal Member]].
 subst st. apply bounded_nth_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
   _ _ _ _ positions_in_range Member).
Qed.
Lemma member60731 : List.In lo_module_0_stmt_60731 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; [apply statement_member; left;reflexivity|reflexivity]. Qed.
Lemma member58693 : List.In lo_module_0_stmt_58693 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; [apply statement_member; right;left;reflexivity|reflexivity]. Qed.
End ProtocolConnections.
