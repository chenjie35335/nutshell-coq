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
Module DUTMemoryArbiterHandshakeBindings.
Definition control_equation_positions := [::61674;65076;57254;57199;64993;57200;57211;57212;57288;57201;57198].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_61674;lo_module_0_stmt_65076;lo_module_0_stmt_57254;lo_module_0_stmt_57199;lo_module_0_stmt_64993;lo_module_0_stmt_57200;lo_module_0_stmt_57211;lo_module_0_stmt_57212;lo_module_0_stmt_57288;lo_module_0_stmt_57201;lo_module_0_stmt_57198].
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
Lemma initial_7226 : TE.vtyp 7226%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 2.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7226 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7226%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_213 : TE.vtyp 213%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_213 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 213%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_214 : TE.vtyp 214%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_214 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 214%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_58 : TE.vtyp 58%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_58 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 58%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_57 : TE.vtyp 57%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_57 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 57%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_7198 : TE.vtyp 7198%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7198 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7198%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_7268 : TE.vtyp 7268%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7268 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7268%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.

Print Assumptions control_equation_pending.
End DUTMemoryArbiterHandshakeBindings.
