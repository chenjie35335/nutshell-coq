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
Module ScoreboardWBWriterOriginBindings.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Lemma initial_41740 : TE.vtyp (41740%num) (C.type_env lo_module_0_ports nut_segment_declarations) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_41740 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (41740%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_41741 : TE.vtyp (41741%num) (C.type_env lo_module_0_ports nut_segment_declarations) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_41741 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (41741%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::21705;21707;21708].
Definition control_equation_statements : seq C.stmt := [::lo_module_0_stmt_21705;lo_module_0_stmt_21707;lo_module_0_stmt_21708].
Lemma control_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) control_equation_positions = control_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_bounds : all (fun n => n < size lo_module_0_stmts) control_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in C.reg_ids lo_module_0_stmts)
 | _ => true end) control_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_member st : List.In st control_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -control_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (N.all_list_member _ _ _ _ control_equation_bounds Member).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold C.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (N.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.

Lemma completion_wire_type {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 TE.vtyp (41740%num) (V.view_types view) = Fuint 1 /\
 TE.vtyp (41741%num) (V.view_types view) = Fuint 1.
Proof.
 split; apply (L.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_41740.
 - exact frame_41740.
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_41741.
 - exact frame_41741.
Qed.
Print Assumptions completion_wire_type.
Print Assumptions control_equation_pending.
End ScoreboardWBWriterOriginBindings.
