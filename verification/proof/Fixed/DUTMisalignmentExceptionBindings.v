(* Ported from NutProof.DUTMisalignmentExceptionBindings. Check statement positions and signal IDs against FixedNutCoreModel. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import UpdatedStatic CheckerSnapshot.
Module DUTMisalignmentExceptionBindings.
Definition control_equation_positions := [::18540;23556;18539;23554;23557;23555;20807;20795;20794;20796;20792;20791;20793;20797;20802;20801;20803;20799;20798;20800;20804;20805;20420;20785;20786;20787;20418;20782;20783;20784;20788;20746;20747;20366;20367;20368;20369;20370;20748;20778;20779;20780;20749;20750;20751;20775;20752;20753;20754;20776;20777;20781;20789;20770;20771;20772;20767;20768;20769;20773;20361;20362;20363;20364;20365;20745;20763;20262;20264;20266;20268;20270;20272;20274;20276;20278;20280;20282;20284;20286;20288;20290;20292;20294;20296;20298;20300;20302;20304;20306;20308;20310;20312;20314;20316;20318;20320;20322;20324;20326;20328;20330;20332;20334;20755;19970;19962;19963;19964;19954;19960;19961;19965;19966;19967;19968;19977;19978;19979;19980;19981;20756;20757;20758;20759;20764;20765;20760;20761;20762;20766;20774;20790;20806].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18540;lo_module_0_stmt_23556;lo_module_0_stmt_18539;lo_module_0_stmt_23554;lo_module_0_stmt_23557;lo_module_0_stmt_23555;lo_module_0_stmt_20807;lo_module_0_stmt_20795;lo_module_0_stmt_20794;lo_module_0_stmt_20796;lo_module_0_stmt_20792;lo_module_0_stmt_20791;lo_module_0_stmt_20793;lo_module_0_stmt_20797;lo_module_0_stmt_20802;lo_module_0_stmt_20801;lo_module_0_stmt_20803;lo_module_0_stmt_20799;lo_module_0_stmt_20798;lo_module_0_stmt_20800;lo_module_0_stmt_20804;lo_module_0_stmt_20805;lo_module_0_stmt_20420;lo_module_0_stmt_20785;lo_module_0_stmt_20786;lo_module_0_stmt_20787;lo_module_0_stmt_20418;lo_module_0_stmt_20782;lo_module_0_stmt_20783;lo_module_0_stmt_20784;lo_module_0_stmt_20788;lo_module_0_stmt_20746;lo_module_0_stmt_20747;lo_module_0_stmt_20366;lo_module_0_stmt_20367;lo_module_0_stmt_20368;lo_module_0_stmt_20369;lo_module_0_stmt_20370;lo_module_0_stmt_20748;lo_module_0_stmt_20778;lo_module_0_stmt_20779;lo_module_0_stmt_20780;lo_module_0_stmt_20749;lo_module_0_stmt_20750;lo_module_0_stmt_20751;lo_module_0_stmt_20775;lo_module_0_stmt_20752;lo_module_0_stmt_20753;lo_module_0_stmt_20754;lo_module_0_stmt_20776;lo_module_0_stmt_20777;lo_module_0_stmt_20781;lo_module_0_stmt_20789;lo_module_0_stmt_20770;lo_module_0_stmt_20771;lo_module_0_stmt_20772;lo_module_0_stmt_20767;lo_module_0_stmt_20768;lo_module_0_stmt_20769;lo_module_0_stmt_20773;lo_module_0_stmt_20361;lo_module_0_stmt_20362;lo_module_0_stmt_20363;lo_module_0_stmt_20364;lo_module_0_stmt_20365;lo_module_0_stmt_20745;lo_module_0_stmt_20763;lo_module_0_stmt_20262;lo_module_0_stmt_20264;lo_module_0_stmt_20266;lo_module_0_stmt_20268;lo_module_0_stmt_20270;lo_module_0_stmt_20272;lo_module_0_stmt_20274;lo_module_0_stmt_20276;lo_module_0_stmt_20278;lo_module_0_stmt_20280;lo_module_0_stmt_20282;lo_module_0_stmt_20284;lo_module_0_stmt_20286;lo_module_0_stmt_20288;lo_module_0_stmt_20290;lo_module_0_stmt_20292;lo_module_0_stmt_20294;lo_module_0_stmt_20296;lo_module_0_stmt_20298;lo_module_0_stmt_20300;lo_module_0_stmt_20302;lo_module_0_stmt_20304;lo_module_0_stmt_20306;lo_module_0_stmt_20308;lo_module_0_stmt_20310;lo_module_0_stmt_20312;lo_module_0_stmt_20314;lo_module_0_stmt_20316;lo_module_0_stmt_20318;lo_module_0_stmt_20320;lo_module_0_stmt_20322;lo_module_0_stmt_20324;lo_module_0_stmt_20326;lo_module_0_stmt_20328;lo_module_0_stmt_20330;lo_module_0_stmt_20332;lo_module_0_stmt_20334;lo_module_0_stmt_20755;lo_module_0_stmt_19970;lo_module_0_stmt_19962;lo_module_0_stmt_19963;lo_module_0_stmt_19964;lo_module_0_stmt_19954;lo_module_0_stmt_19960;lo_module_0_stmt_19961;lo_module_0_stmt_19965;lo_module_0_stmt_19966;lo_module_0_stmt_19967;lo_module_0_stmt_19968;lo_module_0_stmt_19977;lo_module_0_stmt_19978;lo_module_0_stmt_19979;lo_module_0_stmt_19980;lo_module_0_stmt_19981;lo_module_0_stmt_20756;lo_module_0_stmt_20757;lo_module_0_stmt_20758;lo_module_0_stmt_20759;lo_module_0_stmt_20764;lo_module_0_stmt_20765;lo_module_0_stmt_20760;lo_module_0_stmt_20761;lo_module_0_stmt_20762;lo_module_0_stmt_20766;lo_module_0_stmt_20774;lo_module_0_stmt_20790;lo_module_0_stmt_20806].
Lemma control_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) control_equation_positions = control_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_bounds : all (fun n => n < size lo_module_0_stmts) control_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) control_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_member st : List.In st control_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -control_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Definition frontier : seq(VarOrder.T*fgtyp) := [::(80186%num,Fuint 1);(80187%num,Fuint 1);(76021%num,Fuint 1);(76022%num,Fuint 1);(76024%num,Fuint 1);(76025%num,Fuint 1);(76020%num,Fuint 1);(76023%num,Fuint 1);(76026%num,Fuint 1);(76027%num,Fuint 1);(76028%num,Fuint 1);(76029%num,Fuint 1);(76012%num,Fuint 1);(76013%num,Fuint 1);(76014%num,Fuint 1);(76015%num,Fuint 1);(76016%num,Fuint 1);(76017%num,Fuint 1);(76018%num,Fuint 1);(76019%num,Fuint 1);(75987%num,Fuint 1);(75988%num,Fuint 1);(76041%num,Fuint 1)].
(* All 23 frontier entries are wires. The snapshot frame preserves their
   declaration types because no node has any of these wires as its target. *)
Definition checked_types :=
 let te := CheckerSnapshot.CheckerSnapshot.base in
 let nodes := CheckerSnapshot.CheckerSnapshot.table in
 all (fun field => (TE.find field.1 te == Some field.2) &&
   if CheckerSnapshot.CheckerSnapshot.lookup field.1 nodes is None then true else false) frontier.
Lemma canonical_types : checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Definition type_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_20807;lo_module_0_stmt_20795;lo_module_0_stmt_20794;lo_module_0_stmt_20796;lo_module_0_stmt_20792;lo_module_0_stmt_20791;lo_module_0_stmt_20793;lo_module_0_stmt_20797;lo_module_0_stmt_20802;lo_module_0_stmt_20801;lo_module_0_stmt_20803;lo_module_0_stmt_20799;lo_module_0_stmt_20798;lo_module_0_stmt_20800;lo_module_0_stmt_20804;lo_module_0_stmt_20805;lo_module_0_stmt_20420;lo_module_0_stmt_20785;lo_module_0_stmt_20786;lo_module_0_stmt_20787;lo_module_0_stmt_20418;lo_module_0_stmt_20782;lo_module_0_stmt_20783;lo_module_0_stmt_20784;lo_module_0_stmt_20788;lo_module_0_stmt_20746;lo_module_0_stmt_20747;lo_module_0_stmt_20366;lo_module_0_stmt_20367;lo_module_0_stmt_20368;lo_module_0_stmt_20369;lo_module_0_stmt_20370;lo_module_0_stmt_20748;lo_module_0_stmt_20778;lo_module_0_stmt_20779;lo_module_0_stmt_20780;lo_module_0_stmt_20749;lo_module_0_stmt_20750;lo_module_0_stmt_20751;lo_module_0_stmt_20775;lo_module_0_stmt_20752;lo_module_0_stmt_20753;lo_module_0_stmt_20754;lo_module_0_stmt_20776;lo_module_0_stmt_20777;lo_module_0_stmt_20781;lo_module_0_stmt_20789;lo_module_0_stmt_20770;lo_module_0_stmt_20771;lo_module_0_stmt_20772;lo_module_0_stmt_20767;lo_module_0_stmt_20768;lo_module_0_stmt_20769;lo_module_0_stmt_20773;lo_module_0_stmt_20361;lo_module_0_stmt_20362;lo_module_0_stmt_20363;lo_module_0_stmt_20364;lo_module_0_stmt_20365;lo_module_0_stmt_20745;lo_module_0_stmt_20763;lo_module_0_stmt_20262;lo_module_0_stmt_20264;lo_module_0_stmt_20266;lo_module_0_stmt_20268;lo_module_0_stmt_20270;lo_module_0_stmt_20272;lo_module_0_stmt_20274;lo_module_0_stmt_20276;lo_module_0_stmt_20278;lo_module_0_stmt_20280;lo_module_0_stmt_20282;lo_module_0_stmt_20284;lo_module_0_stmt_20286;lo_module_0_stmt_20288;lo_module_0_stmt_20290;lo_module_0_stmt_20292;lo_module_0_stmt_20294;lo_module_0_stmt_20296;lo_module_0_stmt_20298;lo_module_0_stmt_20300;lo_module_0_stmt_20302;lo_module_0_stmt_20304;lo_module_0_stmt_20306;lo_module_0_stmt_20308;lo_module_0_stmt_20310;lo_module_0_stmt_20312;lo_module_0_stmt_20314;lo_module_0_stmt_20316;lo_module_0_stmt_20318;lo_module_0_stmt_20320;lo_module_0_stmt_20322;lo_module_0_stmt_20324;lo_module_0_stmt_20326;lo_module_0_stmt_20328;lo_module_0_stmt_20330;lo_module_0_stmt_20332;lo_module_0_stmt_20334;lo_module_0_stmt_20755;lo_module_0_stmt_19970;lo_module_0_stmt_19962;lo_module_0_stmt_19963;lo_module_0_stmt_19964;lo_module_0_stmt_19954;lo_module_0_stmt_19960;lo_module_0_stmt_19961;lo_module_0_stmt_19965;lo_module_0_stmt_19966;lo_module_0_stmt_19967;lo_module_0_stmt_19968;lo_module_0_stmt_19977;lo_module_0_stmt_19978;lo_module_0_stmt_19979;lo_module_0_stmt_19980;lo_module_0_stmt_19981;lo_module_0_stmt_20756;lo_module_0_stmt_20757;lo_module_0_stmt_20758;lo_module_0_stmt_20759;lo_module_0_stmt_20764;lo_module_0_stmt_20765;lo_module_0_stmt_20760;lo_module_0_stmt_20761;lo_module_0_stmt_20762;lo_module_0_stmt_20766;lo_module_0_stmt_20774;lo_module_0_stmt_20790;lo_module_0_stmt_20806].
Lemma type_tags : all(fun st=>match st with Snode _ _=>true|_=>false end)type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included st : List.In st type_nodes -> List.In st control_equation_statements.
Proof. unfold type_nodes,control_equation_statements. cbn[List.In]. tauto. Qed.
Definition targets1 : seq VarOrder.T := [::80186%num;80187%num;76021%num;76022%num;76024%num;76025%num;76020%num;76023%num;76936%num].
Lemma type_flow1 : check_type_targets targets1(Fuint 1)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets2 : seq VarOrder.T := [::78505%num;78504%num].
Lemma type_flow2 : check_type_targets targets2(Fuint 2)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets4 : seq VarOrder.T := [::78503%num;78502%num].
Lemma type_flow4 : check_type_targets targets4(Fuint 4)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets8 : seq VarOrder.T := [::78494%num;78495%num].
Lemma type_flow8 : check_type_targets targets8(Fuint 8)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets16 : seq VarOrder.T := [::78492%num;78493%num;78466%num].
Lemma type_flow16 : check_type_targets targets16(Fuint 16)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End DUTMisalignmentExceptionBindings.
