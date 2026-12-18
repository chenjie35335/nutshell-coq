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
Module LSUIdleTypes.
Import CheckerRows.CheckerRows.
Definition registers : seq (VarOrder.T*nat) := [::(80153%num,3);(76021%num,1);(76024%num,1);(76059%num,1);(76071%num,1)].
Definition fields := map (fun v=>(v.1,Fuint v.2)) registers.
Definition positions : seq nat := [::18345;18360;18373;18398;18413;18428;18436;18444;18452;18460;18469;18479;18343;18344;18346;18489;18495;18332;18492;18493;18494;18307;18309;18310;18312;18313;18314;18315;18316;18317;18318].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_18345;lo_module_0_stmt_18360;lo_module_0_stmt_18373;lo_module_0_stmt_18398;lo_module_0_stmt_18413;lo_module_0_stmt_18428;lo_module_0_stmt_18436;lo_module_0_stmt_18444;lo_module_0_stmt_18452;lo_module_0_stmt_18460;lo_module_0_stmt_18469;lo_module_0_stmt_18479;lo_module_0_stmt_18343;lo_module_0_stmt_18344;lo_module_0_stmt_18346;lo_module_0_stmt_18489;lo_module_0_stmt_18495;lo_module_0_stmt_18332;lo_module_0_stmt_18492;lo_module_0_stmt_18493;lo_module_0_stmt_18494;lo_module_0_stmt_18307;lo_module_0_stmt_18309;lo_module_0_stmt_18310;lo_module_0_stmt_18312;lo_module_0_stmt_18313;lo_module_0_stmt_18314;lo_module_0_stmt_18315;lo_module_0_stmt_18316;lo_module_0_stmt_18317;lo_module_0_stmt_18318].
Definition targets : seq (VarOrder.T*fgtyp) := [::(80153%num,Fuint 3);(80362%num,Fuint 3);(80232%num,Fuint 3);(80152%num,Fuint 3);(80126%num,Fuint 1);(80225%num,Fuint 1);(80183%num,Fuint 1);(80204%num,Fuint 1);(80211%num,Fuint 1)].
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
End LSUIdleTypes.
