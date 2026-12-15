From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
Module TLBObservationBindings.
Definition positions : seq nat := [::55290;55718;55291;55285;55717;55286;55280;55716;55281;55275;55715;55276;55270;55714;55271;55265;55713;55266;55260;55712;55261;55255;55711;55256;55245;55709;55246;55240;55708;55241;55235;55707;55236].
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_55290;lo_module_0_stmt_55718;lo_module_0_stmt_55291;lo_module_0_stmt_55285;lo_module_0_stmt_55717;lo_module_0_stmt_55286;lo_module_0_stmt_55280;lo_module_0_stmt_55716;lo_module_0_stmt_55281;lo_module_0_stmt_55275;lo_module_0_stmt_55715;lo_module_0_stmt_55276;lo_module_0_stmt_55270;lo_module_0_stmt_55714;lo_module_0_stmt_55271;lo_module_0_stmt_55265;lo_module_0_stmt_55713;lo_module_0_stmt_55266;lo_module_0_stmt_55260;lo_module_0_stmt_55712;lo_module_0_stmt_55261;lo_module_0_stmt_55255;lo_module_0_stmt_55711;lo_module_0_stmt_55256;lo_module_0_stmt_55245;lo_module_0_stmt_55709;lo_module_0_stmt_55246;lo_module_0_stmt_55240;lo_module_0_stmt_55708;lo_module_0_stmt_55241;lo_module_0_stmt_55235;lo_module_0_stmt_55707;lo_module_0_stmt_55236].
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
Lemma node_pending sink body :
 List.In (@Snode VarOrder.T sink body) statements ->
 List.In (@Snode VarOrder.T sink body) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 intro Member. unfold LoCircuit.LoCircuit.pending.
 apply List.filter_In. split; [exact (statement_member _ Member)|reflexivity].
Qed.
End TLBObservationBindings.
