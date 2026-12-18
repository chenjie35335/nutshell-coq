From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import TypeFlowCertificates TypeFlowCheckedFieldsSound.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot.
Module XbarStateTypes.
Import CheckerRows.CheckerRows.
Definition registers : seq (VarOrder.T*nat) := [::(7226%num,2);(7198%num,1);(7268%num,1);(7230%num,4);(45%num,1);(212%num,1);(210%num,4)].
Definition fields := map (fun v=>(v.1,Fuint v.2)) registers.
Definition positions : seq nat := [::94986;94987;94988;94989;94990;94991;94992;94993;94994;94995;94996;94997;94999;95000;95001;95002;95003;95004;95005;95006;95007;95008;95009;95011].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_94986;lo_module_0_stmt_94987;lo_module_0_stmt_94988;lo_module_0_stmt_94989;lo_module_0_stmt_94990;lo_module_0_stmt_94991;lo_module_0_stmt_94992;lo_module_0_stmt_94993;lo_module_0_stmt_94994;lo_module_0_stmt_94995;lo_module_0_stmt_94996;lo_module_0_stmt_94997;lo_module_0_stmt_94999;lo_module_0_stmt_95000;lo_module_0_stmt_95001;lo_module_0_stmt_95002;lo_module_0_stmt_95003;lo_module_0_stmt_95004;lo_module_0_stmt_95005;lo_module_0_stmt_95006;lo_module_0_stmt_95007;lo_module_0_stmt_95008;lo_module_0_stmt_95009;lo_module_0_stmt_95011].
Definition targets : seq (VarOrder.T*fgtyp) := [::(7225%num,Fuint 2)].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma wires : all (fun i=>check_wire S.table S.base i.1 i.2) registers.
Proof. vm_compute. reflexivity. Qed.
Lemma checked : TypeFlowCheckedFieldsSound.TypeFlowCheckedFieldsSound.check_fields targets
 (propagate_node_types nodes (frontier_type_table fields)) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table TE.vtyp positions.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -selected. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Theorem typed : forall id typ, List.In (id,typ) targets -> TE.vtyp id te = typ.
Proof.
 apply (TypeFlowCheckedFieldsSound.TypeFlowCheckedFieldsSound.sound fields nodes targets te); last exact checked.
 - apply List.Forall_forall. move=> p H. apply List.in_map_iff in H as [i [Eq M]]. subst p.
   exact (wire snap i.1 i.2 (N.all_list_member _ _ _ _ wires M)).
 - apply List.Forall_forall. move=> st H. have Ok:= N.all_list_member _ _ _ _ tags H.
   have Present:=member st H. destruct st; try discriminate Ok.
   exact (proj1 (S.nodes snap _ _ Present)).
Qed.
End Runtime.
End XbarStateTypes.
