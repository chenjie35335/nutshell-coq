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
Module CSRPortIFUCacheTypes.
Import CheckerRows.CheckerRows.
Definition registers : seq (VarOrder.T*nat) := [::(5591%num,3);(187%num,1);(156%num,1);(138%num,1);(1409%num,1);(1397%num,1);(136%num,1);(116%num,1);(307%num,1);(295%num,1);(114%num,1);(5585%num,1);(142%num,1);(185%num,1);(5587%num,1)].
Definition fields := map (fun v=>(v.1,Fuint v.2)) registers.
Definition positions : seq nat := [::96891;96892;96893;96894;96895;96871;96872;96874;96875;96876;96896;96897;96898;96899;96900;96901;96902;96903;96904;96905;96906;96907;96908;96909;96910;96911;96912;96913;96914;96915;96916;96917;96918;96919;96920;96922;96885;96886;96881;96882;96883;96884;96887;96939;96940;96941].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_96891;lo_module_0_stmt_96892;lo_module_0_stmt_96893;lo_module_0_stmt_96894;lo_module_0_stmt_96895;lo_module_0_stmt_96871;lo_module_0_stmt_96872;lo_module_0_stmt_96874;lo_module_0_stmt_96875;lo_module_0_stmt_96876;lo_module_0_stmt_96896;lo_module_0_stmt_96897;lo_module_0_stmt_96898;lo_module_0_stmt_96899;lo_module_0_stmt_96900;lo_module_0_stmt_96901;lo_module_0_stmt_96902;lo_module_0_stmt_96903;lo_module_0_stmt_96904;lo_module_0_stmt_96905;lo_module_0_stmt_96906;lo_module_0_stmt_96907;lo_module_0_stmt_96908;lo_module_0_stmt_96909;lo_module_0_stmt_96910;lo_module_0_stmt_96911;lo_module_0_stmt_96912;lo_module_0_stmt_96913;lo_module_0_stmt_96914;lo_module_0_stmt_96915;lo_module_0_stmt_96916;lo_module_0_stmt_96917;lo_module_0_stmt_96918;lo_module_0_stmt_96919;lo_module_0_stmt_96920;lo_module_0_stmt_96922;lo_module_0_stmt_96885;lo_module_0_stmt_96886;lo_module_0_stmt_96881;lo_module_0_stmt_96882;lo_module_0_stmt_96883;lo_module_0_stmt_96884;lo_module_0_stmt_96887;lo_module_0_stmt_96939;lo_module_0_stmt_96940;lo_module_0_stmt_96941].
Definition targets : seq (VarOrder.T*fgtyp) := [::(5591%num,Fuint 3);(5590%num,Fuint 3);(5587%num,Fuint 1);(5586%num,Fuint 1);(5585%num,Fuint 1);(5596%num,Fuint 1);(5669%num,Fuint 1);(5670%num,Fuint 1);(5667%num,Fuint 1);(5666%num,Fuint 1);(5665%num,Fuint 1);(5663%num,Fuint 1);(5660%num,Fuint 1)].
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
End CSRPortIFUCacheTypes.
