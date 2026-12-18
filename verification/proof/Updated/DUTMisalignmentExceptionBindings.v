(* Ported from NutProof.DUTMisalignmentExceptionBindings. Check statement positions and signal IDs against UpdatedNutCoreModel. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel TypeFlowCertificates.
From NutUpdated Require Import UpdatedStatic CheckerSnapshot.
Module DUTMisalignmentExceptionBindings.
Definition control_equation_positions := [::18534;23550;18533;23548;23551;23549;20801;20789;20788;20790;20786;20785;20787;20791;20796;20795;20797;20793;20792;20794;20798;20799;20414;20779;20780;20781;20412;20776;20777;20778;20782;20740;20741;20360;20361;20362;20363;20364;20742;20772;20773;20774;20743;20744;20745;20769;20746;20747;20748;20770;20771;20775;20783;20764;20765;20766;20761;20762;20763;20767;20355;20356;20357;20358;20359;20739;20757;20256;20258;20260;20262;20264;20266;20268;20270;20272;20274;20276;20278;20280;20282;20284;20286;20288;20290;20292;20294;20296;20298;20300;20302;20304;20306;20308;20310;20312;20314;20316;20318;20320;20322;20324;20326;20328;20749;19964;19956;19957;19958;19948;19954;19955;19959;19960;19961;19962;19971;19972;19973;19974;19975;20750;20751;20752;20753;20758;20759;20754;20755;20756;20760;20768;20784;20800].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18534;lo_module_0_stmt_23550;lo_module_0_stmt_18533;lo_module_0_stmt_23548;lo_module_0_stmt_23551;lo_module_0_stmt_23549;lo_module_0_stmt_20801;lo_module_0_stmt_20789;lo_module_0_stmt_20788;lo_module_0_stmt_20790;lo_module_0_stmt_20786;lo_module_0_stmt_20785;lo_module_0_stmt_20787;lo_module_0_stmt_20791;lo_module_0_stmt_20796;lo_module_0_stmt_20795;lo_module_0_stmt_20797;lo_module_0_stmt_20793;lo_module_0_stmt_20792;lo_module_0_stmt_20794;lo_module_0_stmt_20798;lo_module_0_stmt_20799;lo_module_0_stmt_20414;lo_module_0_stmt_20779;lo_module_0_stmt_20780;lo_module_0_stmt_20781;lo_module_0_stmt_20412;lo_module_0_stmt_20776;lo_module_0_stmt_20777;lo_module_0_stmt_20778;lo_module_0_stmt_20782;lo_module_0_stmt_20740;lo_module_0_stmt_20741;lo_module_0_stmt_20360;lo_module_0_stmt_20361;lo_module_0_stmt_20362;lo_module_0_stmt_20363;lo_module_0_stmt_20364;lo_module_0_stmt_20742;lo_module_0_stmt_20772;lo_module_0_stmt_20773;lo_module_0_stmt_20774;lo_module_0_stmt_20743;lo_module_0_stmt_20744;lo_module_0_stmt_20745;lo_module_0_stmt_20769;lo_module_0_stmt_20746;lo_module_0_stmt_20747;lo_module_0_stmt_20748;lo_module_0_stmt_20770;lo_module_0_stmt_20771;lo_module_0_stmt_20775;lo_module_0_stmt_20783;lo_module_0_stmt_20764;lo_module_0_stmt_20765;lo_module_0_stmt_20766;lo_module_0_stmt_20761;lo_module_0_stmt_20762;lo_module_0_stmt_20763;lo_module_0_stmt_20767;lo_module_0_stmt_20355;lo_module_0_stmt_20356;lo_module_0_stmt_20357;lo_module_0_stmt_20358;lo_module_0_stmt_20359;lo_module_0_stmt_20739;lo_module_0_stmt_20757;lo_module_0_stmt_20256;lo_module_0_stmt_20258;lo_module_0_stmt_20260;lo_module_0_stmt_20262;lo_module_0_stmt_20264;lo_module_0_stmt_20266;lo_module_0_stmt_20268;lo_module_0_stmt_20270;lo_module_0_stmt_20272;lo_module_0_stmt_20274;lo_module_0_stmt_20276;lo_module_0_stmt_20278;lo_module_0_stmt_20280;lo_module_0_stmt_20282;lo_module_0_stmt_20284;lo_module_0_stmt_20286;lo_module_0_stmt_20288;lo_module_0_stmt_20290;lo_module_0_stmt_20292;lo_module_0_stmt_20294;lo_module_0_stmt_20296;lo_module_0_stmt_20298;lo_module_0_stmt_20300;lo_module_0_stmt_20302;lo_module_0_stmt_20304;lo_module_0_stmt_20306;lo_module_0_stmt_20308;lo_module_0_stmt_20310;lo_module_0_stmt_20312;lo_module_0_stmt_20314;lo_module_0_stmt_20316;lo_module_0_stmt_20318;lo_module_0_stmt_20320;lo_module_0_stmt_20322;lo_module_0_stmt_20324;lo_module_0_stmt_20326;lo_module_0_stmt_20328;lo_module_0_stmt_20749;lo_module_0_stmt_19964;lo_module_0_stmt_19956;lo_module_0_stmt_19957;lo_module_0_stmt_19958;lo_module_0_stmt_19948;lo_module_0_stmt_19954;lo_module_0_stmt_19955;lo_module_0_stmt_19959;lo_module_0_stmt_19960;lo_module_0_stmt_19961;lo_module_0_stmt_19962;lo_module_0_stmt_19971;lo_module_0_stmt_19972;lo_module_0_stmt_19973;lo_module_0_stmt_19974;lo_module_0_stmt_19975;lo_module_0_stmt_20750;lo_module_0_stmt_20751;lo_module_0_stmt_20752;lo_module_0_stmt_20753;lo_module_0_stmt_20758;lo_module_0_stmt_20759;lo_module_0_stmt_20754;lo_module_0_stmt_20755;lo_module_0_stmt_20756;lo_module_0_stmt_20760;lo_module_0_stmt_20768;lo_module_0_stmt_20784;lo_module_0_stmt_20800].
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
Definition frontier : seq(VarOrder.T*fgtyp) := [::(80174%num,Fuint 1);(80175%num,Fuint 1);(76009%num,Fuint 1);(76010%num,Fuint 1);(76012%num,Fuint 1);(76013%num,Fuint 1);(76008%num,Fuint 1);(76011%num,Fuint 1);(76014%num,Fuint 1);(76015%num,Fuint 1);(76016%num,Fuint 1);(76017%num,Fuint 1);(76000%num,Fuint 1);(76001%num,Fuint 1);(76002%num,Fuint 1);(76003%num,Fuint 1);(76004%num,Fuint 1);(76005%num,Fuint 1);(76006%num,Fuint 1);(76007%num,Fuint 1);(75975%num,Fuint 1);(75976%num,Fuint 1);(76029%num,Fuint 1)].
(* All 23 frontier entries are wires. The snapshot frame preserves their
   declaration types because no node has any of these wires as its target. *)
Definition checked_types :=
 let te := CheckerSnapshot.CheckerSnapshot.base in
 let nodes := CheckerSnapshot.CheckerSnapshot.table in
 all (fun field => (TE.find field.1 te == Some field.2) &&
   if CheckerSnapshot.CheckerSnapshot.lookup field.1 nodes is None then true else false) frontier.
Lemma canonical_types : checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Definition type_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_20801;lo_module_0_stmt_20789;lo_module_0_stmt_20788;lo_module_0_stmt_20790;lo_module_0_stmt_20786;lo_module_0_stmt_20785;lo_module_0_stmt_20787;lo_module_0_stmt_20791;lo_module_0_stmt_20796;lo_module_0_stmt_20795;lo_module_0_stmt_20797;lo_module_0_stmt_20793;lo_module_0_stmt_20792;lo_module_0_stmt_20794;lo_module_0_stmt_20798;lo_module_0_stmt_20799;lo_module_0_stmt_20414;lo_module_0_stmt_20779;lo_module_0_stmt_20780;lo_module_0_stmt_20781;lo_module_0_stmt_20412;lo_module_0_stmt_20776;lo_module_0_stmt_20777;lo_module_0_stmt_20778;lo_module_0_stmt_20782;lo_module_0_stmt_20740;lo_module_0_stmt_20741;lo_module_0_stmt_20360;lo_module_0_stmt_20361;lo_module_0_stmt_20362;lo_module_0_stmt_20363;lo_module_0_stmt_20364;lo_module_0_stmt_20742;lo_module_0_stmt_20772;lo_module_0_stmt_20773;lo_module_0_stmt_20774;lo_module_0_stmt_20743;lo_module_0_stmt_20744;lo_module_0_stmt_20745;lo_module_0_stmt_20769;lo_module_0_stmt_20746;lo_module_0_stmt_20747;lo_module_0_stmt_20748;lo_module_0_stmt_20770;lo_module_0_stmt_20771;lo_module_0_stmt_20775;lo_module_0_stmt_20783;lo_module_0_stmt_20764;lo_module_0_stmt_20765;lo_module_0_stmt_20766;lo_module_0_stmt_20761;lo_module_0_stmt_20762;lo_module_0_stmt_20763;lo_module_0_stmt_20767;lo_module_0_stmt_20355;lo_module_0_stmt_20356;lo_module_0_stmt_20357;lo_module_0_stmt_20358;lo_module_0_stmt_20359;lo_module_0_stmt_20739;lo_module_0_stmt_20757;lo_module_0_stmt_20256;lo_module_0_stmt_20258;lo_module_0_stmt_20260;lo_module_0_stmt_20262;lo_module_0_stmt_20264;lo_module_0_stmt_20266;lo_module_0_stmt_20268;lo_module_0_stmt_20270;lo_module_0_stmt_20272;lo_module_0_stmt_20274;lo_module_0_stmt_20276;lo_module_0_stmt_20278;lo_module_0_stmt_20280;lo_module_0_stmt_20282;lo_module_0_stmt_20284;lo_module_0_stmt_20286;lo_module_0_stmt_20288;lo_module_0_stmt_20290;lo_module_0_stmt_20292;lo_module_0_stmt_20294;lo_module_0_stmt_20296;lo_module_0_stmt_20298;lo_module_0_stmt_20300;lo_module_0_stmt_20302;lo_module_0_stmt_20304;lo_module_0_stmt_20306;lo_module_0_stmt_20308;lo_module_0_stmt_20310;lo_module_0_stmt_20312;lo_module_0_stmt_20314;lo_module_0_stmt_20316;lo_module_0_stmt_20318;lo_module_0_stmt_20320;lo_module_0_stmt_20322;lo_module_0_stmt_20324;lo_module_0_stmt_20326;lo_module_0_stmt_20328;lo_module_0_stmt_20749;lo_module_0_stmt_19964;lo_module_0_stmt_19956;lo_module_0_stmt_19957;lo_module_0_stmt_19958;lo_module_0_stmt_19948;lo_module_0_stmt_19954;lo_module_0_stmt_19955;lo_module_0_stmt_19959;lo_module_0_stmt_19960;lo_module_0_stmt_19961;lo_module_0_stmt_19962;lo_module_0_stmt_19971;lo_module_0_stmt_19972;lo_module_0_stmt_19973;lo_module_0_stmt_19974;lo_module_0_stmt_19975;lo_module_0_stmt_20750;lo_module_0_stmt_20751;lo_module_0_stmt_20752;lo_module_0_stmt_20753;lo_module_0_stmt_20758;lo_module_0_stmt_20759;lo_module_0_stmt_20754;lo_module_0_stmt_20755;lo_module_0_stmt_20756;lo_module_0_stmt_20760;lo_module_0_stmt_20768;lo_module_0_stmt_20784;lo_module_0_stmt_20800].
Lemma type_tags : all(fun st=>match st with Snode _ _=>true|_=>false end)type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included st : List.In st type_nodes -> List.In st control_equation_statements.
Proof. unfold type_nodes,control_equation_statements. cbn[List.In]. tauto. Qed.
Definition targets1 : seq VarOrder.T := [::80174%num;80175%num;76009%num;76010%num;76012%num;76013%num;76008%num;76011%num;76924%num].
Lemma type_flow1 : check_type_targets targets1(Fuint 1)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets2 : seq VarOrder.T := [::78493%num;78492%num].
Lemma type_flow2 : check_type_targets targets2(Fuint 2)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets4 : seq VarOrder.T := [::78491%num;78490%num].
Lemma type_flow4 : check_type_targets targets4(Fuint 4)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets8 : seq VarOrder.T := [::78482%num;78483%num].
Lemma type_flow8 : check_type_targets targets8(Fuint 8)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets16 : seq VarOrder.T := [::78480%num;78481%num;78454%num].
Lemma type_flow16 : check_type_targets targets16(Fuint 16)(propagate_node_types type_nodes(frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End DUTMisalignmentExceptionBindings.
