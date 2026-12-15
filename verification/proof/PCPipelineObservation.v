From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 WBUPCContract WBUPCTypes CommitPCContract CommitPCTypes
 NutCoreSegmentCertificates FastLoSegments ReferenceAddPathTypeMembers
 TypeFlowCertificates X0ConnectionEquations OriginalX0Assertion
 ParameterizedRFTransitionCone.
Module PCPipelineObservation.




Lemma pc8007_initial : TE.vtyp (8007%num)
 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 39.
Proof. vm_compute. reflexivity. Qed.
Lemma pc8007_frame : all
 (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8007%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::56476;21761;56557].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_56476;lo_module_0_stmt_21761;lo_module_0_stmt_56557].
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
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem ex_pc_output choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8316%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc (7676%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have P1 : List.In lo_module_0_stmt_56476 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply control_equation_pending. by left. }
 have P2 : List.In lo_module_0_stmt_21761 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply control_equation_pending. right. by left. }
 have T1 : TE.vtyp (8007%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 39.
 { apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   - rewrite type_env_filter nut_segment_declarations_correct. exact pc8007_initial.
   - exact pc8007_frame. }
 have T2 : TE.vtyp (8316%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 39.
 {apply WBUPCContract.WBUPCContract.pc_type. right. by left. }
 have E1 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8007%num) (7676%num) 39 P1 T1.
 have E2 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8316%num) (8007%num) 39 P2 T2.
 rewrite E1 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E2.
 exact E2.
Qed.
Theorem wb_pc_input choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc (7564%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have P : List.In lo_module_0_stmt_56557 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply control_equation_pending. right. right. by left. }
 have T : TE.vtyp (7919%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 39.
 {apply CommitPCContract.CommitPCContract.pc_type. by left. }
 exact (NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7919%num) (7564%num) 39 P T).
Qed.
Theorem ex_pc_to_wb_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) = false ->
 Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc (7676%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Capture.
 rewrite (wb_pc_input choices p1 s0 i1 s1 after).
 rewrite (WBUPCContract.WBUPCContract.wbu_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after Capture).
 rewrite (ex_pc_output choices p0 older i0 s0 before).
 by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
(* A payload chain, not a claim that either later token is valid.  Validity,
   flush handling, uniqueness, and reference architectural PC remain separate. *)
Theorem ex_pc_to_checker_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = false ->
 Store.acc (8601%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2) =
 CommitPCContract.CommitPCContract.pc_sign_extension39
   (firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc (7676%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Proof.
 move=> Capture.
 rewrite (CommitPCContract.CommitPCContract.checker_pc_two_views
   choices p1 p2 s0 i1 s1 i2 s2 v1 v2).
 by rewrite (ex_pc_to_wb_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
Qed.
Print Assumptions ex_pc_output.
Print Assumptions wb_pc_input.
Print Assumptions ex_pc_to_wb_two_views.
Print Assumptions ex_pc_to_checker_three_views.
End PCPipelineObservation.
