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
Module DUTMemoryBackendCacheResponseBindings.
Definition control_equation_positions := [::64674;61505;65059;57239;57203;57202;64994;65082;57260;57237;57210;57209;57208;57207;64971;61514;65057;61670].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_64674;lo_module_0_stmt_61505;lo_module_0_stmt_65059;lo_module_0_stmt_57239;lo_module_0_stmt_57203;lo_module_0_stmt_57202;lo_module_0_stmt_64994;lo_module_0_stmt_65082;lo_module_0_stmt_57260;lo_module_0_stmt_57237;lo_module_0_stmt_57210;lo_module_0_stmt_57209;lo_module_0_stmt_57208;lo_module_0_stmt_57207;lo_module_0_stmt_64971;lo_module_0_stmt_61514;lo_module_0_stmt_65057;lo_module_0_stmt_61670].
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
Lemma initial_1068 : TE.vtyp 1068%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_1068 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 1068%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_1067 : TE.vtyp 1067%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_1067 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 1067%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_90 : TE.vtyp 90%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_90 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 90%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_89 : TE.vtyp 89%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_89 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 89%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_212 : TE.vtyp 212%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_212 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 212%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_211 : TE.vtyp 211%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_211 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 211%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_46 : TE.vtyp 46%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_46 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 46%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_45 : TE.vtyp 45%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_45 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 45%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_258 : TE.vtyp 258%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_258 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 258%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_257 : TE.vtyp 257%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_257 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 257%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_94 : TE.vtyp 94%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_94 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 94%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_7196 : TE.vtyp 7196%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 2.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7196 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7196%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_216 : TE.vtyp 216%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_216 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 216%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_230 : TE.vtyp 230%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_230 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 230%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_244 : TE.vtyp 244%num (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_244 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside 244%num) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.

Print Assumptions control_equation_pending.
End DUTMemoryBackendCacheResponseBindings.
