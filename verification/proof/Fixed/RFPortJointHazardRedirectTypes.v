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
Module RFJointHazardRedirectTypes.
Import CheckerRows.CheckerRows.
Definition registers : seq (VarOrder.T*nat) := [::(75994%num,1);(76041%num,1)].
Definition fields := map (fun v=>(v.1,Fuint v.2)) registers.
Definition positions : seq nat := [::20807;20744;20840;20841;20842;20843;20335;19962;19963;19964;19954;19960;19961;19965;19966;19967;19968;20336].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_20807;lo_module_0_stmt_20744;lo_module_0_stmt_20840;lo_module_0_stmt_20841;lo_module_0_stmt_20842;lo_module_0_stmt_20843;lo_module_0_stmt_20335;lo_module_0_stmt_19962;lo_module_0_stmt_19963;lo_module_0_stmt_19964;lo_module_0_stmt_19954;lo_module_0_stmt_19960;lo_module_0_stmt_19961;lo_module_0_stmt_19965;lo_module_0_stmt_19966;lo_module_0_stmt_19967;lo_module_0_stmt_19968;lo_module_0_stmt_20336].
Definition targets : seq (VarOrder.T*fgtyp) := [::(77895%num,Fuint 1);(78459%num,Fuint 1);(78351%num,Fuint 1)].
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
End RFJointHazardRedirectTypes.
