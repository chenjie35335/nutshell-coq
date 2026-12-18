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
Module RFJointWalkFlagTypes.
Import CheckerRows.CheckerRows.
Definition registers : seq (VarOrder.T*nat) := [::(4288%num,1);(3616%num,1);(3610%num,1);(3700%num,1);(3604%num,1)].
Definition fields := map (fun v=>(v.1,Fuint v.2)) registers.
Definition positions : seq nat := [::97677;97715;97718;97852;97857;97861;97875;97889;97892;97991;97992;97993;97994;97995;97996;97997;97999;98000;98001;98002;98003;98004;97675;97847;97848;97849].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_97677;lo_module_0_stmt_97715;lo_module_0_stmt_97718;lo_module_0_stmt_97852;lo_module_0_stmt_97857;lo_module_0_stmt_97861;lo_module_0_stmt_97875;lo_module_0_stmt_97889;lo_module_0_stmt_97892;lo_module_0_stmt_97991;lo_module_0_stmt_97992;lo_module_0_stmt_97993;lo_module_0_stmt_97994;lo_module_0_stmt_97995;lo_module_0_stmt_97996;lo_module_0_stmt_97997;lo_module_0_stmt_97999;lo_module_0_stmt_98000;lo_module_0_stmt_98001;lo_module_0_stmt_98002;lo_module_0_stmt_98003;lo_module_0_stmt_98004;lo_module_0_stmt_97675;lo_module_0_stmt_97847;lo_module_0_stmt_97848;lo_module_0_stmt_97849].
Definition targets : seq (VarOrder.T*fgtyp) := [::(3604%num,Fuint 1);(3610%num,Fuint 1);(3616%num,Fuint 1);(3700%num,Fuint 1);(4287%num,Fuint 1);(4288%num,Fuint 1);(4937%num,Fuint 1);(4938%num,Fuint 1);(4944%num,Fuint 1);(4945%num,Fuint 1);(4946%num,Fuint 1);(4948%num,Fuint 1);(4949%num,Fuint 1);(4951%num,Fuint 1);(5034%num,Fuint 1);(5035%num,Fuint 1);(5040%num,Fuint 1);(5041%num,Fuint 1);(5058%num,Fuint 1);(5075%num,Fuint 1);(5081%num,Fuint 1);(5087%num,Fuint 1);(5088%num,Fuint 1);(5089%num,Fuint 1);(5201%num,Fuint 1);(5222%num,Fuint 1)].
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
End RFJointWalkFlagTypes.
