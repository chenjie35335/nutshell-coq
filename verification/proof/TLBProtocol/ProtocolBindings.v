From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
Module ProtocolBindings.
Definition positions : seq nat := [::59704;59734;59735;59910;59736;60055;60053;60051;60056;60054;60052;60089;60088;60087;60105;60104;60103;60122;60121;60120;60582;60581;60580;59925;59919;59913;57825;57843;57848;57806;57873;58014;58012;58010;58015;58013;58011;58049;58048;58047;58065;58064;58063;58082;58081;58080;58543;58542;58541;57821;57815;57809].
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_59704;lo_module_0_stmt_59734;lo_module_0_stmt_59735;lo_module_0_stmt_59910;lo_module_0_stmt_59736;lo_module_0_stmt_60055;lo_module_0_stmt_60053;lo_module_0_stmt_60051;lo_module_0_stmt_60056;lo_module_0_stmt_60054;lo_module_0_stmt_60052;lo_module_0_stmt_60089;lo_module_0_stmt_60088;lo_module_0_stmt_60087;lo_module_0_stmt_60105;lo_module_0_stmt_60104;lo_module_0_stmt_60103;lo_module_0_stmt_60122;lo_module_0_stmt_60121;lo_module_0_stmt_60120;lo_module_0_stmt_60582;lo_module_0_stmt_60581;lo_module_0_stmt_60580;lo_module_0_stmt_59925;lo_module_0_stmt_59919;lo_module_0_stmt_59913;lo_module_0_stmt_57825;lo_module_0_stmt_57843;lo_module_0_stmt_57848;lo_module_0_stmt_57806;lo_module_0_stmt_57873;lo_module_0_stmt_58014;lo_module_0_stmt_58012;lo_module_0_stmt_58010;lo_module_0_stmt_58015;lo_module_0_stmt_58013;lo_module_0_stmt_58011;lo_module_0_stmt_58049;lo_module_0_stmt_58048;lo_module_0_stmt_58047;lo_module_0_stmt_58065;lo_module_0_stmt_58064;lo_module_0_stmt_58063;lo_module_0_stmt_58082;lo_module_0_stmt_58081;lo_module_0_stmt_58080;lo_module_0_stmt_58543;lo_module_0_stmt_58542;lo_module_0_stmt_58541;lo_module_0_stmt_57821;lo_module_0_stmt_57815;lo_module_0_stmt_57809].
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
End ProtocolBindings.
