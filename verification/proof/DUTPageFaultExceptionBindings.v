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
From NutProof Require NutCoreValidIfTypeTable DUTMisalignmentExceptionBindings.
Module DUTPageFaultExceptionBindings.
Definition control_equation_positions := [::61522;61523;61526;64683;56543;21954;18110;17771;64680;64681;56539;56540;22018;22019;61461;63949;17487;19765;19767;20129;20132;20131;20134;20135;20136;20137;20153;20154].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_61522;lo_module_0_stmt_61523;lo_module_0_stmt_61526;lo_module_0_stmt_64683;lo_module_0_stmt_56543;lo_module_0_stmt_21954;lo_module_0_stmt_18110;lo_module_0_stmt_17771;lo_module_0_stmt_64680;lo_module_0_stmt_64681;lo_module_0_stmt_56539;lo_module_0_stmt_56540;lo_module_0_stmt_22018;lo_module_0_stmt_22019;lo_module_0_stmt_61461;lo_module_0_stmt_63949;lo_module_0_stmt_17487;lo_module_0_stmt_19765;lo_module_0_stmt_19767;lo_module_0_stmt_20129;lo_module_0_stmt_20132;lo_module_0_stmt_20131;lo_module_0_stmt_20134;lo_module_0_stmt_20135;lo_module_0_stmt_20136;lo_module_0_stmt_20137;lo_module_0_stmt_20153;lo_module_0_stmt_20154].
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

Definition fields : seq VarOrder.T := [::1055%num;1053%num;1741%num;1050%num;7937%num;41561%num;44943%num;44973%num;1056%num;1054%num;7942%num;7941%num;41490%num;41489%num].
Definition checked_fields := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun id=>TE.find id table==Some(Fuint 1))fields|None=>false end.
Lemma canonical_fields : checked_fields=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets1 : seq VarOrder.T := [::43129%num;43127%num;43204%num;43202%num;43203%num;43201%num].
Lemma type_flow1 : check_type_targets targets1(Fuint 1)(propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets2 : seq VarOrder.T := [::43297%num;43298%num].
Lemma type_flow2 : check_type_targets targets2(Fuint 2)(propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets4 : seq VarOrder.T := [::43296%num;43295%num].
Lemma type_flow4 : check_type_targets targets4(Fuint 4)(propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets8 : seq VarOrder.T := [::43294%num;43293%num].
Lemma type_flow8 : check_type_targets targets8(Fuint 8)(propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets16 : seq VarOrder.T := [::43278%num;43277%num;43251%num].
Lemma type_flow16 : check_type_targets targets16(Fuint 16)(propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions canonical_fields.
End DUTPageFaultExceptionBindings.
