From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 CommitPCBindings CommitPCTypes ParameterizedRFTransitionCone.
Module CommitPCContract.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.

(* Exact circuit sign extension, retaining normalization at each node.  The
   input is the 39-bit WB PC wire.  No width premise is imposed on an arbitrary
   view; the expression explicitly records what the actual circuit computes. *)
Definition pc_sign_bit pc := firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
 (extract 0 0 (firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 38 38 pc))).
Definition pc_sign_extension39 pc := firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (cat pc (firrtl.LoCircuit.LoCircuit.fit (Fuint 25)
   (if ~~ is_zero (pc_sign_bit pc) then nseq 25 true else nseq 25 false))).

Lemma pc_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id width :
 List.In (id,Fuint width) commit_pc_type_frontier ->
 TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint width.
Proof.
 move=> Member. exact (proj1 (List.Forall_forall _ _)
   (commit_pc_types_in_view choices phase previous inputs states view)
   (id,Fuint width) Member).
Qed.
Lemma extension_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8385%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 pc_sign_extension39 (Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have P1 : List.In lo_module_0_stmt_55751 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.CommitPCBindings.CommitPCBindings.control_equation_pending. by left. }
 have P2 : List.In lo_module_0_stmt_55752 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.CommitPCBindings.CommitPCBindings.control_equation_pending. right. by left. }
 have P3 : List.In lo_module_0_stmt_55753 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.CommitPCBindings.CommitPCBindings.control_equation_pending. right. right. by left. }
 have P4 : List.In lo_module_0_stmt_55754 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.CommitPCBindings.CommitPCBindings.control_equation_pending. right. right. right. by left. }
 have [_ [w1 [E1 S1]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P1.
 change (Some (extract 38 38 (Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w1) in E1.
 have Eq1 := Some_inj E1. subst w1.
 change (Store.acc (8615%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 38 38 (Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in S1.
 have [_ [w2 [E2 S2]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P2.
 change (Some (extract 0 0 (Store.acc (8615%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w2) in E2.
 have Eq2 := Some_inj E2. subst w2.
 change (Store.acc (8614%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (8615%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in S2.
 rewrite S1 in S2.
 have [T3 [w3 [E3 S3]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P3.
 change (TE.vtyp (8613%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 25) in T3.
 change (Some (if ~~ is_zero (Store.acc (8614%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false) = Some w3) in E3.
 have Eq3 := Some_inj E3. subst w3.
 change (Store.acc (8613%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 25)
   (if ~~ is_zero (Store.acc (8614%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false)) in S3.
 rewrite S2 in S3.
 have PCType : TE.vtyp (7919%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 39.
 {apply pc_type. by left. }
 have [_ [w4 [E4 S4]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P4.
 change (Some (LoFirrtl.ebinop_op Bcat
   (TE.vtyp (8613%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))
   (TE.vtyp (7919%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))
   (Store.acc (8613%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   (Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w4) in E4.
 rewrite T3 PCType in E4.
 change (Some (cat (Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   (Store.acc (8613%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w4) in E4.
 have Eq4 := Some_inj E4. subst w4.
 cbn [LoFirrtl.type_of_fexpr] in S4. rewrite T3 PCType in S4.
 change (Store.acc (8385%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
   (cat (Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
        (Store.acc (8613%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in S4.
 rewrite S3 in S4. exact S4.
Qed.

Theorem commit_pc_next choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8386%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 pc_sign_extension39 (Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have [word [Value Next]] := NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view (8386%num) 64 (7923%num)
 NutProof.CommitPCBindings.CommitPCBindings.pc_decl_prefix NutProof.CommitPCBindings.CommitPCBindings.pc_decl_suffix NutProof.CommitPCBindings.CommitPCBindings.pc_drive_prefix NutProof.CommitPCBindings.CommitPCBindings.pc_drive_suffix NutProof.CommitPCBindings.CommitPCBindings.pc_driver_body
 NutProof.CommitPCBindings.CommitPCBindings.pc_decl_split NutProof.CommitPCBindings.CommitPCBindings.pc_drive_split NutProof.CommitPCBindings.CommitPCBindings.pc_reg_member NutProof.CommitPCBindings.CommitPCBindings.pc_decl_before NutProof.CommitPCBindings.CommitPCBindings.pc_decl_after NutProof.CommitPCBindings.CommitPCBindings.pc_drive_after.
 change (Some (Store.acc (8385%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = Some word) in Value.
 have Equal := Some_inj Value. rewrite -Equal in Next.
 rewrite (extension_in_view choices phase previous inputs states view) in Next.
 unfold pc_sign_extension39 in Next.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Next.
 exact Next.
Qed.
Theorem commit_pc_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (8386%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 pc_sign_extension39 (Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (8386%num) 64 (7923%num)
 NutProof.CommitPCBindings.CommitPCBindings.pc_decl_prefix NutProof.CommitPCBindings.CommitPCBindings.pc_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 NutProof.CommitPCBindings.CommitPCBindings.pc_decl_split NutProof.CommitPCBindings.CommitPCBindings.pc_decl_after NutProof.CommitPCBindings.CommitPCBindings.pc_pending_frame.
 rewrite Carry. exact (commit_pc_next choices p0 older i0 s0 before).
Qed.
Theorem checker_pc_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (8601%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 pc_sign_extension39 (Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 have Alias : List.In lo_module_0_stmt_55877 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.CommitPCBindings.CommitPCBindings.control_equation_pending. right. right. right. right. by left. }
 have Typ : TE.vtyp (8601%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types after) = Fuint 64.
 {apply pc_type. right. by left. }
 have Value := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection after (8601%num) (8386%num) 64 Alias Typ.
 rewrite (commit_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after) in Value.
 unfold pc_sign_extension39 in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Value.
 exact Value.
Qed.
Lemma pc_sign_extension_width pc : size (pc_sign_extension39 pc) = 64.
Proof.
 unfold pc_sign_extension39.
 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Print Assumptions extension_in_view.
Print Assumptions commit_pc_two_views.
Print Assumptions checker_pc_two_views.
Print Assumptions pc_sign_extension_width.
End CommitPCContract.
