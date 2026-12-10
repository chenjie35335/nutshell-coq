From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
  NutCoreSegmentCertificates FastLoSegments ReferenceAddPathTypeMembers
 TypeFlowCertificates X0ConnectionEquations OriginalX0Assertion
 ParameterizedRFTransitionCone.
Module DUTBitwiseDestinationTypes.
Definition control_equation_positions := [::11334;11208;11335;11344;11209;11336;11345;11210;11337;11346;11211;11338;11347;11212;11339;11348;11222;11223;11230;11224;11231;11225;11232;11226;11233;11227;11234;11228;11235;11229;11236;11280;11340;11349;11246;11247;11254;11248;11255;11249;11256;11250;11257;11251;11258;11252;11259;11253;11260;11282;11341;11350;11342;11351;11343;11352;11357;11358].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_11334;lo_module_0_stmt_11208;lo_module_0_stmt_11335;lo_module_0_stmt_11344;lo_module_0_stmt_11209;lo_module_0_stmt_11336;lo_module_0_stmt_11345;lo_module_0_stmt_11210;lo_module_0_stmt_11337;lo_module_0_stmt_11346;lo_module_0_stmt_11211;lo_module_0_stmt_11338;lo_module_0_stmt_11347;lo_module_0_stmt_11212;lo_module_0_stmt_11339;lo_module_0_stmt_11348;lo_module_0_stmt_11222;lo_module_0_stmt_11223;lo_module_0_stmt_11230;lo_module_0_stmt_11224;lo_module_0_stmt_11231;lo_module_0_stmt_11225;lo_module_0_stmt_11232;lo_module_0_stmt_11226;lo_module_0_stmt_11233;lo_module_0_stmt_11227;lo_module_0_stmt_11234;lo_module_0_stmt_11228;lo_module_0_stmt_11235;lo_module_0_stmt_11229;lo_module_0_stmt_11236;lo_module_0_stmt_11280;lo_module_0_stmt_11340;lo_module_0_stmt_11349;lo_module_0_stmt_11246;lo_module_0_stmt_11247;lo_module_0_stmt_11254;lo_module_0_stmt_11248;lo_module_0_stmt_11255;lo_module_0_stmt_11249;lo_module_0_stmt_11256;lo_module_0_stmt_11250;lo_module_0_stmt_11257;lo_module_0_stmt_11251;lo_module_0_stmt_11258;lo_module_0_stmt_11252;lo_module_0_stmt_11259;lo_module_0_stmt_11253;lo_module_0_stmt_11260;lo_module_0_stmt_11282;lo_module_0_stmt_11341;lo_module_0_stmt_11350;lo_module_0_stmt_11342;lo_module_0_stmt_11351;lo_module_0_stmt_11343;lo_module_0_stmt_11352;lo_module_0_stmt_11357;lo_module_0_stmt_11358].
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
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.

Lemma type_equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall(type_node_equation(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))control_equation_statements.
Proof.
 apply(formal_node_equations_give_type_equations choices phase [::] _ (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. intros st Member.
 have Nodes:all(fun st=>match st with Snode _ _=>true|_=>false end)control_equation_statements=true by reflexivity.
 have IsNode:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Nodes Member.
 destruct st;try discriminate.
 exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (control_equation_pending _ Member)).
Qed.
Lemma certificate5 :check_type_targets [::50263%num;49999%num](Fuint 5)(propagate_node_types control_equation_statements(frontier_type_table [::]))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem actual_type5 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id [::50263%num;49999%num] ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 apply(checked_type_targets_sound [::]control_equation_statements [::50263%num;49999%num](Fuint 5)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - exact(type_equations view).
 - exact certificate5.
Qed.
Print Assumptions actual_type5.
End DUTBitwiseDestinationTypes.
