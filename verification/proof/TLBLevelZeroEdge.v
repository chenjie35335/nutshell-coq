From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TLBLevelZeroBindings TLBLevelZeroSemantics
 ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module TLBLevelZeroEdge.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module B := TLBLevelZeroBindings.TLBLevelZeroBindings.
Module Z := TLBLevelZeroSemantics.TLBLevelZeroSemantics.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem next_level_zero {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (8858%num) (C.next_registers (A.view_state view)) = nseq 7 false.
Proof.
 have Types id : List.In id B.wires -> TE.vtyp id (A.view_types view) = Fuint (B.wire_width id).
 { intro Member. apply L.lane_type_from_frame.
   - exact (elimT eqP (N.all_list_member _ _ _ _ B.wire_types Member)).
   - exact (N.all_list_member _ _ _ _ B.wire_frames Member). }
 have T8426 : TE.vtyp (8426%num) (A.view_types view) = Fuint 2.
 { apply Types. cbn [B.wires List.In]; tauto. }
 have T8857 : TE.vtyp (8857%num) (A.view_types view) = Fuint 7.
 { apply Types. cbn [B.wires List.In]; tauto. }
 have Pending st : List.In st B.statements -> List.In st (C.pending lo_module_0_stmts).
 { exact (B.pending st). }
 have M55295 : List.In lo_module_0_stmt_55295 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [B.statements List.In]; tauto. }
 have M55301 : List.In lo_module_0_stmt_55301 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [B.statements List.In]; tauto. }
 have M55302 : List.In lo_module_0_stmt_55302 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [B.statements List.In]; tauto. }
 have M55322 : List.In lo_module_0_stmt_55322 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [B.statements List.In]; tauto. }
 have M55691 : List.In lo_module_0_stmt_55691 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [B.statements List.In]; tauto. }
 have [_ Zero] := Z.level_zero_choices choices phase [::] (A.view_types view) (L.lane_store view)
 T8426 (A.view_nodes view _ _ M55295) (A.view_nodes view _ _ M55301)
 (A.view_nodes view _ _ M55302) (A.view_nodes view _ _ M55322).
 have Alias := L.lane_reference_connection view (8857%num) (8883%num) 7 M55691 T8857.
 rewrite Zero in Alias. change (Store.acc (8857%num) (L.lane_store view) = nseq 7 false) in Alias.
 have [word [Value Next]] := L.lane_driver_value view (8858%num) 7 (8605%num)
 B.level0_decl_prefix B.level0_decl_suffix B.level0_drive_prefix B.level0_drive_suffix
 B.level0_driver_body B.level0_decl_split B.level0_drive_split B.level0_is_reg
 B.level0_decl_before B.level0_decl_after B.level0_drive_after.
 rewrite F.invalid_free_value in Value; last reflexivity.
 have Word := Some_inj Value. rewrite <- Word in Next.
 unfold B.level0_driver_body in Next. rewrite P.value_mux in Next.
 cbn [LoFirrtl.type_of_fexpr] in Next. rewrite T8857 !P.value_ref Alias in Next.
 case: (is_zero (Store.acc (8604%num) (L.lane_store view))) Next; exact (fun H => H).
Qed.
End TLBLevelZeroEdge.
