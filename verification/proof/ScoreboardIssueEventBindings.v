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
Module ScoreboardIssueEventBindings.




Definition control_equation_positions := [::16477;55995;56462].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16477;lo_module_0_stmt_55995;lo_module_0_stmt_56462].
Lemma control_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) control_equation_positions = control_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_bounds : all (fun n => n < size lo_module_0_stmts) control_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) control_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_member st : List.In st control_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -control_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_bounds Member).
Qed.
Lemma ready_alias_initial : TE.vtyp (8031%num)
 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma ready_alias_frame : all
 (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8031%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.

Lemma ready_alias_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (8031%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
Proof.
 apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact ready_alias_initial.
 - exact ready_alias_frame.
Qed.
Print Assumptions control_equation_pending.
Print Assumptions ready_alias_type.
End ScoreboardIssueEventBindings.
