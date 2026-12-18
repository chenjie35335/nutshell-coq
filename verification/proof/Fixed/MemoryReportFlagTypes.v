From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot.
Module MemoryReportFlagTypes.
Import CheckerRows.CheckerRows.
Definition registers : seq VarOrder.T := [::13%num;11%num;105%num;93%num;1068%num].
Definition fields := map (fun v=>(v,Fuint 1)) registers.
Definition positions : seq nat := [::101590;101591;101605;101606;101607;101608;101609;101610;101623].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_101590;lo_module_0_stmt_101591;lo_module_0_stmt_101605;lo_module_0_stmt_101606;lo_module_0_stmt_101607;lo_module_0_stmt_101608;lo_module_0_stmt_101609;lo_module_0_stmt_101610;lo_module_0_stmt_101623].
Definition targets : seq VarOrder.T := [::13%num;11%num;1835%num;1852%num;1808%num].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma wires : all (fun i=>check_wire S.table S.base i 1) registers.
Proof. vm_compute. reflexivity. Qed.
Lemma checked : check_type_targets targets (Fuint 1)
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
Theorem typed : forall id, List.In id targets -> TE.vtyp id te = Fuint 1.
Proof.
 apply (checked_type_targets_sound fields nodes targets (Fuint 1) te); last exact checked.
 - apply List.Forall_forall. move=> p H. apply List.in_map_iff in H as [i [Eq M]]. subst p.
   exact (wire snap i 1 (N.all_list_member _ _ _ _ wires M)).
 - apply List.Forall_forall. move=> st H. have Ok:= N.all_list_member _ _ _ _ tags H.
   have Present:=member st H. destruct st; try discriminate Ok.
   exact (proj1 (S.nodes snap _ _ Present)).
Qed.
End Runtime.
End MemoryReportFlagTypes.
