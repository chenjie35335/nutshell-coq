From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion X0ConnectionEquations.
Module CSRIdConeBindings.



Strategy -100 [nut_pending nut_initial_known].
Definition mhartid_positions := [::21352;21415;21861;44283;51754;54064;54255;54256;54491;54647;55534;55826;55915;56244;56683].
Definition mhartid_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21352;lo_module_0_stmt_21415;lo_module_0_stmt_21861;lo_module_0_stmt_44283;lo_module_0_stmt_51754;lo_module_0_stmt_54064;lo_module_0_stmt_54255;lo_module_0_stmt_54256;lo_module_0_stmt_54491;lo_module_0_stmt_54647;lo_module_0_stmt_55534;lo_module_0_stmt_55826;lo_module_0_stmt_55915;lo_module_0_stmt_56244;lo_module_0_stmt_56683].
Lemma mhartid_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) mhartid_positions = mhartid_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_bounds : all (fun n => n < size lo_module_0_stmts) mhartid_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) mhartid_statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition mhartid_wires : seq VarOrder.T := [::(7752%num);(8249%num);(8527%num);(9005%num);(9689%num);(9690%num);(9840%num);(41656%num);(41903%num);(41904%num)].
Lemma mhartid_wire_types : all (fun id => TE.vtyp id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == Fuint 64) mhartid_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_wire_frames : all (fun id => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) lo_module_0_stmts) mhartid_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_member st : List.In st mhartid_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -mhartid_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mhartid_bounds Member).
Qed.
Definition mimpid_positions := [::21351;21414;21860;44285;51753;54063;54253;54254;54490;54646;55530;55825;55914;56243;56682].
Definition mimpid_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21351;lo_module_0_stmt_21414;lo_module_0_stmt_21860;lo_module_0_stmt_44285;lo_module_0_stmt_51753;lo_module_0_stmt_54063;lo_module_0_stmt_54253;lo_module_0_stmt_54254;lo_module_0_stmt_54490;lo_module_0_stmt_54646;lo_module_0_stmt_55530;lo_module_0_stmt_55825;lo_module_0_stmt_55914;lo_module_0_stmt_56243;lo_module_0_stmt_56682].
Lemma mimpid_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) mimpid_positions = mimpid_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_bounds : all (fun n => n < size lo_module_0_stmts) mimpid_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) mimpid_statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition mimpid_wires : seq VarOrder.T := [::(7754%num);(8250%num);(8529%num);(9008%num);(9691%num);(9692%num);(9842%num);(41657%num);(41905%num);(41906%num)].
Lemma mimpid_wire_types : all (fun id => TE.vtyp id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == Fuint 64) mimpid_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_wire_frames : all (fun id => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) lo_module_0_stmts) mimpid_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_member st : List.In st mimpid_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -mimpid_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mimpid_bounds Member).
Qed.
Definition marchid_positions := [::21350;21413;21859;44287;51752;54062;54251;54252;54489;54645;55526;55824;55913;56242;56681].
Definition marchid_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21350;lo_module_0_stmt_21413;lo_module_0_stmt_21859;lo_module_0_stmt_44287;lo_module_0_stmt_51752;lo_module_0_stmt_54062;lo_module_0_stmt_54251;lo_module_0_stmt_54252;lo_module_0_stmt_54489;lo_module_0_stmt_54645;lo_module_0_stmt_55526;lo_module_0_stmt_55824;lo_module_0_stmt_55913;lo_module_0_stmt_56242;lo_module_0_stmt_56681].
Lemma marchid_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) marchid_positions = marchid_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_bounds : all (fun n => n < size lo_module_0_stmts) marchid_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) marchid_statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition marchid_wires : seq VarOrder.T := [::(7756%num);(8251%num);(8531%num);(9011%num);(9693%num);(9694%num);(9844%num);(41658%num);(41907%num);(41908%num)].
Lemma marchid_wire_types : all (fun id => TE.vtyp id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == Fuint 64) marchid_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_wire_frames : all (fun id => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) lo_module_0_stmts) marchid_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_member st : List.In st marchid_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -marchid_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ marchid_bounds Member).
Qed.
Definition mvendorid_positions := [::21349;21412;21858;44289;51751;54061;54249;54250;54488;54644;55522;55823;55912;56241;56680].
Definition mvendorid_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21349;lo_module_0_stmt_21412;lo_module_0_stmt_21858;lo_module_0_stmt_44289;lo_module_0_stmt_51751;lo_module_0_stmt_54061;lo_module_0_stmt_54249;lo_module_0_stmt_54250;lo_module_0_stmt_54488;lo_module_0_stmt_54644;lo_module_0_stmt_55522;lo_module_0_stmt_55823;lo_module_0_stmt_55912;lo_module_0_stmt_56241;lo_module_0_stmt_56680].
Lemma mvendorid_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) mvendorid_positions = mvendorid_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_bounds : all (fun n => n < size lo_module_0_stmts) mvendorid_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) mvendorid_statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition mvendorid_wires : seq VarOrder.T := [::(7758%num);(8252%num);(8533%num);(9014%num);(9695%num);(9696%num);(9846%num);(41659%num);(41909%num);(41910%num)].
Lemma mvendorid_wire_types : all (fun id => TE.vtyp id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == Fuint 64) mvendorid_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_wire_frames : all (fun id => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) lo_module_0_stmts) mvendorid_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_member st : List.In st mvendorid_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -mvendorid_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mvendorid_bounds Member).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma mhartid_pending st : List.In st mhartid_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (mhartid_member _ Member).
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mhartid_filter Member).
Qed.
Lemma mimpid_pending st : List.In st mimpid_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (mimpid_member _ Member).
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mimpid_filter Member).
Qed.
Lemma marchid_pending st : List.In st marchid_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (marchid_member _ Member).
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ marchid_filter Member).
Qed.
Lemma mvendorid_pending st : List.In st mvendorid_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (mvendorid_member _ Member).
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mvendorid_filter Member).
Qed.
End CSRIdConeBindings.
