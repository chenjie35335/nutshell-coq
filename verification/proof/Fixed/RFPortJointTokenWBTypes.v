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
Module RFJointTokenWBTypes.
Import CheckerRows.CheckerRows.
Definition registers : seq (VarOrder.T*nat) := [::(3622%num,1)].
Definition fields := map (fun v=>(v.1,Fuint v.2)) registers.
Definition positions : seq nat := [::97346;97363;97362;97364;97387;97388;97392;97294;97311;97310;97312;97335;97336;97393;97394;97242;97259;97258;97260;97283;97284;97389;97186;97204;97203;97205;97231;97232;97390;97391;97395;97396;97397;97468;97470;97471;97472;97473;97474;97476;97477;97645;97646].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_97346;lo_module_0_stmt_97363;lo_module_0_stmt_97362;lo_module_0_stmt_97364;lo_module_0_stmt_97387;lo_module_0_stmt_97388;lo_module_0_stmt_97392;lo_module_0_stmt_97294;lo_module_0_stmt_97311;lo_module_0_stmt_97310;lo_module_0_stmt_97312;lo_module_0_stmt_97335;lo_module_0_stmt_97336;lo_module_0_stmt_97393;lo_module_0_stmt_97394;lo_module_0_stmt_97242;lo_module_0_stmt_97259;lo_module_0_stmt_97258;lo_module_0_stmt_97260;lo_module_0_stmt_97283;lo_module_0_stmt_97284;lo_module_0_stmt_97389;lo_module_0_stmt_97186;lo_module_0_stmt_97204;lo_module_0_stmt_97203;lo_module_0_stmt_97205;lo_module_0_stmt_97231;lo_module_0_stmt_97232;lo_module_0_stmt_97390;lo_module_0_stmt_97391;lo_module_0_stmt_97395;lo_module_0_stmt_97396;lo_module_0_stmt_97397;lo_module_0_stmt_97468;lo_module_0_stmt_97470;lo_module_0_stmt_97471;lo_module_0_stmt_97472;lo_module_0_stmt_97473;lo_module_0_stmt_97474;lo_module_0_stmt_97476;lo_module_0_stmt_97477;lo_module_0_stmt_97645;lo_module_0_stmt_97646].
Definition targets : seq (VarOrder.T*fgtyp) := [::(4947%num,Fuint 1)].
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
End RFJointTokenWBTypes.
