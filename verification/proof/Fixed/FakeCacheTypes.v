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
Module FakeCacheTypes.
Import CheckerRows.CheckerRows.
Definition registers : seq (VarOrder.T*nat) := [::(3436%num,3);(213%num,1);(58%num,1);(43%num,1);(1387%num,1);(1375%num,1);(41%num,1);(21%num,1);(293%num,1);(281%num,1);(19%num,1);(3430%num,1);(46%num,1);(211%num,1);(3432%num,1)].
Definition fields := map (fun v=>(v.1,Fuint v.2)) registers.
Definition positions : seq nat := [::99448;99449;99450;99451;99452;99428;99429;99431;99432;99433;99453;99454;99455;99456;99457;99458;99459;99460;99461;99462;99463;99464;99465;99466;99467;99468;99469;99470;99471;99472;99473;99474;99475;99476;99477;99479;99442;99443;99438;99439;99440;99441;99444;99496;99497;99498].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_99448;lo_module_0_stmt_99449;lo_module_0_stmt_99450;lo_module_0_stmt_99451;lo_module_0_stmt_99452;lo_module_0_stmt_99428;lo_module_0_stmt_99429;lo_module_0_stmt_99431;lo_module_0_stmt_99432;lo_module_0_stmt_99433;lo_module_0_stmt_99453;lo_module_0_stmt_99454;lo_module_0_stmt_99455;lo_module_0_stmt_99456;lo_module_0_stmt_99457;lo_module_0_stmt_99458;lo_module_0_stmt_99459;lo_module_0_stmt_99460;lo_module_0_stmt_99461;lo_module_0_stmt_99462;lo_module_0_stmt_99463;lo_module_0_stmt_99464;lo_module_0_stmt_99465;lo_module_0_stmt_99466;lo_module_0_stmt_99467;lo_module_0_stmt_99468;lo_module_0_stmt_99469;lo_module_0_stmt_99470;lo_module_0_stmt_99471;lo_module_0_stmt_99472;lo_module_0_stmt_99473;lo_module_0_stmt_99474;lo_module_0_stmt_99475;lo_module_0_stmt_99476;lo_module_0_stmt_99477;lo_module_0_stmt_99479;lo_module_0_stmt_99442;lo_module_0_stmt_99443;lo_module_0_stmt_99438;lo_module_0_stmt_99439;lo_module_0_stmt_99440;lo_module_0_stmt_99441;lo_module_0_stmt_99444;lo_module_0_stmt_99496;lo_module_0_stmt_99497;lo_module_0_stmt_99498].
Definition targets : seq (VarOrder.T*fgtyp) := [::(3436%num,Fuint 3);(3435%num,Fuint 3);(3432%num,Fuint 1);(3431%num,Fuint 1);(3430%num,Fuint 1);(3442%num,Fuint 1);(3515%num,Fuint 1);(3437%num,Fuint 1);(3513%num,Fuint 1);(3512%num,Fuint 1);(3511%num,Fuint 1);(3509%num,Fuint 1);(3506%num,Fuint 1)].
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
End FakeCacheTypes.
