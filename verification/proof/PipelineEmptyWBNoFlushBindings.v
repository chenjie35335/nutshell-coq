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
Module PipelineEmptyWBNoFlushBindings.
Definition control_equation_positions := [::55739;55869;56334;64544;15582;9503;9593;15568;63809;64672;56238;56531;55989;56106].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55739;lo_module_0_stmt_55869;lo_module_0_stmt_56334;lo_module_0_stmt_64544;lo_module_0_stmt_15582;lo_module_0_stmt_9503;lo_module_0_stmt_9593;lo_module_0_stmt_15568;lo_module_0_stmt_63809;lo_module_0_stmt_64672;lo_module_0_stmt_56238;lo_module_0_stmt_56531;lo_module_0_stmt_55989;lo_module_0_stmt_56106].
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
Lemma initial_7915 : TE.vtyp 7915%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7915 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7915%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_7921 : TE.vtyp 7921%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7921 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7921%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_8159 : TE.vtyp 8159%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_8159 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 8159%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_1323 : TE.vtyp 1323%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_1323 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 1323%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_1324 : TE.vtyp 1324%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_1324 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 1324%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_46584 : TE.vtyp 46584%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_46584 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 46584%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_46599 : TE.vtyp 46599%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 4.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_46599 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 46599%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_1861 : TE.vtyp 1861%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 4.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_1861 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 1861%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_1072 : TE.vtyp 1072%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 2.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_1072 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 1072%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_7951 : TE.vtyp 7951%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7951 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7951%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.

Print Assumptions control_equation_pending.
End PipelineEmptyWBNoFlushBindings.
