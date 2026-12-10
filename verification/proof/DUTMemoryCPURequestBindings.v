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
Module DUTMemoryCPURequestBindings.
Definition control_equation_positions := [::57121;57120;57119;57118;57187;57177;57193;57264;64965].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_57121;lo_module_0_stmt_57120;lo_module_0_stmt_57119;lo_module_0_stmt_57118;lo_module_0_stmt_57187;lo_module_0_stmt_57177;lo_module_0_stmt_57193;lo_module_0_stmt_57264;lo_module_0_stmt_64965].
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
Lemma initial_7258 : TE.vtyp 7258%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 2.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7258 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7258%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_7204 : TE.vtyp 7204%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7204 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7204%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_7210 : TE.vtyp 7210%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7210 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7210%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_7216 : TE.vtyp 7216%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7216 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7216%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_7222 : TE.vtyp 7222%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7222 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7222%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_7268 : TE.vtyp 7268%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7268 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7268%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_270 : TE.vtyp 270%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_270 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 270%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_269 : TE.vtyp 269%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_269 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 269%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.

Print Assumptions control_equation_pending.
End DUTMemoryCPURequestBindings.
