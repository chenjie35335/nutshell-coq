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
Module LSUResponseStateTypes.
Import CheckerRows.CheckerRows.
Definition registers : seq (VarOrder.T*nat) := [::(80154%num,1);(80157%num,1);(80161%num,1);(80162%num,1);(80190%num,1);(80196%num,1);(80158%num,1);(80174%num,1);(80169%num,7);(80458%num,2)].
Definition fields := map (fun v=>(v.1,Fuint v.2)) registers.
Definition positions : seq nat := [::17940;17923;17924;17925;17926;17927;17929;17934;17931;17935;17936;17930;17932;17933;17937;17938;17939;17943;17944;17941;17942;17945;17946;17947;17948;17949;17950;17951;17952;17953;17954].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_17940;lo_module_0_stmt_17923;lo_module_0_stmt_17924;lo_module_0_stmt_17925;lo_module_0_stmt_17926;lo_module_0_stmt_17927;lo_module_0_stmt_17929;lo_module_0_stmt_17934;lo_module_0_stmt_17931;lo_module_0_stmt_17935;lo_module_0_stmt_17936;lo_module_0_stmt_17930;lo_module_0_stmt_17932;lo_module_0_stmt_17933;lo_module_0_stmt_17937;lo_module_0_stmt_17938;lo_module_0_stmt_17939;lo_module_0_stmt_17943;lo_module_0_stmt_17944;lo_module_0_stmt_17941;lo_module_0_stmt_17942;lo_module_0_stmt_17945;lo_module_0_stmt_17946;lo_module_0_stmt_17947;lo_module_0_stmt_17948;lo_module_0_stmt_17949;lo_module_0_stmt_17950;lo_module_0_stmt_17951;lo_module_0_stmt_17952;lo_module_0_stmt_17953;lo_module_0_stmt_17954].
Definition targets : seq (VarOrder.T*fgtyp) := [::(80154%num,Fuint 1);(80157%num,Fuint 1);(80161%num,Fuint 1);(80162%num,Fuint 1);(80190%num,Fuint 1);(80196%num,Fuint 1);(80464%num,Fuint 1);(80519%num,Fuint 1);(80458%num,Fuint 2);(80457%num,Fuint 2)].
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
End LSUResponseStateTypes.
