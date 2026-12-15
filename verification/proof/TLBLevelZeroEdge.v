From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TLBLevelZeroBindings TLBLevelZeroSemantics
 ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module TLBLevelZeroEdge.








Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Theorem next_level_zero {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8858%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = nseq 7 false.
Proof.
 have Types id : List.In id NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.wires -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint (NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.wire_width id).
 { intro Member. apply NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame.
   - exact (elimT eqP (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.wire_types Member)).
   - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.wire_frames Member). }
 have T8426 : TE.vtyp (8426%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2.
 { apply Types. cbn [NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.wires List.In]; tauto. }
 have T8857 : TE.vtyp (8857%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 7.
 { apply Types. cbn [NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.wires List.In]; tauto. }
 have Pending st : List.In st NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { exact (NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.pending st). }
 have M55295 : List.In lo_module_0_stmt_55295 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.statements List.In]; tauto. }
 have M55301 : List.In lo_module_0_stmt_55301 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.statements List.In]; tauto. }
 have M55302 : List.In lo_module_0_stmt_55302 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.statements List.In]; tauto. }
 have M55322 : List.In lo_module_0_stmt_55322 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.statements List.In]; tauto. }
 have M55691 : List.In lo_module_0_stmt_55691 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.statements List.In]; tauto. }
 have [_ Zero] := NutProof.TLBLevelZeroSemantics.TLBLevelZeroSemantics.level_zero_choices choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 T8426 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ M55295) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ M55301)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ M55302) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ M55322).
 have Alias := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8857%num) (8883%num) 7 M55691 T8857.
 rewrite Zero in Alias. change (Store.acc (8857%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 7 false) in Alias.
 have [word [Value Next]] := NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view (8858%num) 7 (8605%num)
 NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_prefix NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_suffix NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_drive_prefix NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_drive_suffix
 NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_driver_body NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_split NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_drive_split NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_is_reg
 NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_before NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_after NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_drive_after.
 rewrite firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value in Value; last reflexivity.
 have Word := Some_inj Value. rewrite <- Word in Next.
 unfold NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.level0_driver_body in Next. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Next.
 cbn [LoFirrtl.type_of_fexpr] in Next. rewrite T8857 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Alias in Next.
 case: (is_zero (Store.acc (8604%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) Next; exact (fun H => H).
Qed.
End TLBLevelZeroEdge.
