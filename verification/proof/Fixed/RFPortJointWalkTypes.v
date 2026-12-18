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
Module RFJointWalkTypes.
Import CheckerRows.CheckerRows.
Definition registers : seq (VarOrder.T*nat) := [::(4298%num,3);(3622%num,1);(3598%num,1)].
Definition fields := map (fun v=>(v.1,Fuint v.2)) registers.
Definition positions : seq nat := [::97711;97716;97722;97723;97765;97792;97793;97801;97812;97818;97834;97844;97845;97850;97854;97855;97858;97866;97876;97890;97498;97500;97502;97503;97504;97346;97363;97362;97364;97387;97388;97392;97294;97311;97310;97312;97335;97336;97393;97394;97242;97259;97258;97260;97283;97284;97389;97186;97204;97203;97205;97231;97232;97390;97391;97395;97396;97397;97505;97507;97508;97559;97561;97562;97563;97564;97565;97597;97599;97600;97601;97602;97603;97604;97605;97606;97607;97608;97609;97610;97611;97614;97615;97616;97617;97618;97620;97622;97623;97624;97625;97506;97626;97627;97628;97629;97630;97631;97632;97633;97634;97635;97636;97637;97638;97639;97640;97641].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_97711;lo_module_0_stmt_97716;lo_module_0_stmt_97722;lo_module_0_stmt_97723;lo_module_0_stmt_97765;lo_module_0_stmt_97792;lo_module_0_stmt_97793;lo_module_0_stmt_97801;lo_module_0_stmt_97812;lo_module_0_stmt_97818;lo_module_0_stmt_97834;lo_module_0_stmt_97844;lo_module_0_stmt_97845;lo_module_0_stmt_97850;lo_module_0_stmt_97854;lo_module_0_stmt_97855;lo_module_0_stmt_97858;lo_module_0_stmt_97866;lo_module_0_stmt_97876;lo_module_0_stmt_97890;lo_module_0_stmt_97498;lo_module_0_stmt_97500;lo_module_0_stmt_97502;lo_module_0_stmt_97503;lo_module_0_stmt_97504;lo_module_0_stmt_97346;lo_module_0_stmt_97363;lo_module_0_stmt_97362;lo_module_0_stmt_97364;lo_module_0_stmt_97387;lo_module_0_stmt_97388;lo_module_0_stmt_97392;lo_module_0_stmt_97294;lo_module_0_stmt_97311;lo_module_0_stmt_97310;lo_module_0_stmt_97312;lo_module_0_stmt_97335;lo_module_0_stmt_97336;lo_module_0_stmt_97393;lo_module_0_stmt_97394;lo_module_0_stmt_97242;lo_module_0_stmt_97259;lo_module_0_stmt_97258;lo_module_0_stmt_97260;lo_module_0_stmt_97283;lo_module_0_stmt_97284;lo_module_0_stmt_97389;lo_module_0_stmt_97186;lo_module_0_stmt_97204;lo_module_0_stmt_97203;lo_module_0_stmt_97205;lo_module_0_stmt_97231;lo_module_0_stmt_97232;lo_module_0_stmt_97390;lo_module_0_stmt_97391;lo_module_0_stmt_97395;lo_module_0_stmt_97396;lo_module_0_stmt_97397;lo_module_0_stmt_97505;lo_module_0_stmt_97507;lo_module_0_stmt_97508;lo_module_0_stmt_97559;lo_module_0_stmt_97561;lo_module_0_stmt_97562;lo_module_0_stmt_97563;lo_module_0_stmt_97564;lo_module_0_stmt_97565;lo_module_0_stmt_97597;lo_module_0_stmt_97599;lo_module_0_stmt_97600;lo_module_0_stmt_97601;lo_module_0_stmt_97602;lo_module_0_stmt_97603;lo_module_0_stmt_97604;lo_module_0_stmt_97605;lo_module_0_stmt_97606;lo_module_0_stmt_97607;lo_module_0_stmt_97608;lo_module_0_stmt_97609;lo_module_0_stmt_97610;lo_module_0_stmt_97611;lo_module_0_stmt_97614;lo_module_0_stmt_97615;lo_module_0_stmt_97616;lo_module_0_stmt_97617;lo_module_0_stmt_97618;lo_module_0_stmt_97620;lo_module_0_stmt_97622;lo_module_0_stmt_97623;lo_module_0_stmt_97624;lo_module_0_stmt_97625;lo_module_0_stmt_97506;lo_module_0_stmt_97626;lo_module_0_stmt_97627;lo_module_0_stmt_97628;lo_module_0_stmt_97629;lo_module_0_stmt_97630;lo_module_0_stmt_97631;lo_module_0_stmt_97632;lo_module_0_stmt_97633;lo_module_0_stmt_97634;lo_module_0_stmt_97635;lo_module_0_stmt_97636;lo_module_0_stmt_97637;lo_module_0_stmt_97638;lo_module_0_stmt_97639;lo_module_0_stmt_97640;lo_module_0_stmt_97641].
Definition targets : seq (VarOrder.T*fgtyp) := [::(5249%num,Fuint 1);(5252%num,Fuint 1);(5253%num,Fuint 1);(5254%num,Fuint 1);(5255%num,Fuint 1);(5256%num,Fuint 1);(5257%num,Fuint 1);(5280%num,Fuint 1);(5283%num,Fuint 1);(5284%num,Fuint 1);(5285%num,Fuint 1);(5286%num,Fuint 1);(5287%num,Fuint 1);(5288%num,Fuint 1);(4297%num,Fuint 3);(4298%num,Fuint 3);(5038%num,Fuint 3);(5039%num,Fuint 3);(5056%num,Fuint 3);(5057%num,Fuint 3);(5069%num,Fuint 3);(5070%num,Fuint 3);(5099%num,Fuint 3);(5107%num,Fuint 3);(5114%num,Fuint 3);(5115%num,Fuint 3);(5126%num,Fuint 3);(5133%num,Fuint 3)].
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
End RFJointWalkTypes.
