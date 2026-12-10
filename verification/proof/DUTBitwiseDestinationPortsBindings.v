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
Module DUTBitwiseDestinationPortsBindings.
Definition control_equation_positions := [::11760;13369;15502;11761;13370;15503].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_11760;lo_module_0_stmt_13369;lo_module_0_stmt_15502;lo_module_0_stmt_11761;lo_module_0_stmt_13370;lo_module_0_stmt_15503].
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
Lemma initial_48459 : TE.vtyp 48459%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_48459 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 48459%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_46665 : TE.vtyp 46665%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_46665 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 46665%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_3343 : TE.vtyp 3343%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_3343 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 3343%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_48458 : TE.vtyp 48458%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 5.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_48458 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 48458%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_46664 : TE.vtyp 46664%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 5.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_46664 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 46664%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_3342 : TE.vtyp 3342%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 5.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_3342 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 3342%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.

Print Assumptions control_equation_pending.
End DUTBitwiseDestinationPortsBindings.
