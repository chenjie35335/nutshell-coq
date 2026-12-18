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
Module ITLBMetadataTypes.
Import CheckerRows.CheckerRows.
Definition registers : seq(VarOrder.T*nat) := [::(5881%num,1);(5727%num,1);(5725%num,1);(5723%num,4);(5721%num,121);(5893%num,121);(5890%num,121);(5887%num,121);(5884%num,121)].
Definition fields := map(fun v=>(v.1,Fuint v.2))registers.
Definition positions : seq nat := [::96573;96574;96575;96576;96577;96578;96579;96580;96581;96582;96583;96584;96585;96586;96587;96588;96589;96590;96591;96592;96593;96594;96595;96596;96597;96598;96599;96600;96601;96602;96603;96604;96605;96606].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_96573;lo_module_0_stmt_96574;lo_module_0_stmt_96575;lo_module_0_stmt_96576;lo_module_0_stmt_96577;lo_module_0_stmt_96578;lo_module_0_stmt_96579;lo_module_0_stmt_96580;lo_module_0_stmt_96581;lo_module_0_stmt_96582;lo_module_0_stmt_96583;lo_module_0_stmt_96584;lo_module_0_stmt_96585;lo_module_0_stmt_96586;lo_module_0_stmt_96587;lo_module_0_stmt_96588;lo_module_0_stmt_96589;lo_module_0_stmt_96590;lo_module_0_stmt_96591;lo_module_0_stmt_96592;lo_module_0_stmt_96593;lo_module_0_stmt_96594;lo_module_0_stmt_96595;lo_module_0_stmt_96596;lo_module_0_stmt_96597;lo_module_0_stmt_96598;lo_module_0_stmt_96599;lo_module_0_stmt_96600;lo_module_0_stmt_96601;lo_module_0_stmt_96602;lo_module_0_stmt_96603;lo_module_0_stmt_96604;lo_module_0_stmt_96605;lo_module_0_stmt_96606].
Definition targets : seq(VarOrder.T*fgtyp) := [::(5918%num,Fuint 1);(5917%num,Fuint 1);(5880%num,Fuint 1);(5900%num,Fuint 1);(5915%num,Fuint 1);(5916%num,Fuint 1);(5914%num,Fuint 4);(5913%num,Fuint 4);(5906%num,Fuint 121);(5912%num,Fuint 1);(5910%num,Fuint 1);(5908%num,Fuint 1);(5905%num,Fuint 1);(5911%num,Fuint 121);(5903%num,Fuint 121);(5909%num,Fuint 121);(5902%num,Fuint 121);(5907%num,Fuint 121);(5901%num,Fuint 121);(5904%num,Fuint 121);(5899%num,Fuint 121);(5891%num,Fuint 121);(5888%num,Fuint 121);(5885%num,Fuint 121);(5882%num,Fuint 121);(5894%num,Fuint 1);(5898%num,Fuint 121);(5897%num,Fuint 121);(5896%num,Fuint 121);(5895%num,Fuint 121);(5892%num,Fuint 121);(5889%num,Fuint 121);(5886%num,Fuint 121);(5883%num,Fuint 121)].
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
End ITLBMetadataTypes.
