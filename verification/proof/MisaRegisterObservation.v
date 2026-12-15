(* Draft: prepared without compilation while root tool dependencies rebuild. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion X0ConnectionEquations.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone DUTAdd64SelectionTypes LoExpressionFacts.
Module MisaRegisterObservation.






Strategy -100 [nut_pending nut_initial_known].
Definition misa_positions := [::21348;21411;21857;56240;56679;55822;55911;54487;55518].
Definition misa_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21348;lo_module_0_stmt_21411;lo_module_0_stmt_21857;lo_module_0_stmt_56240;lo_module_0_stmt_56679;lo_module_0_stmt_55822;lo_module_0_stmt_55911;lo_module_0_stmt_54487;lo_module_0_stmt_55518].
Lemma misa_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) misa_positions = misa_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_bounds : all (fun n => n < size lo_module_0_stmts) misa_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) misa_statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition misa_wires : seq VarOrder.T := [::41911%num;41912%num;41660%num;8253%num;7760%num;8535%num;9017%num].
Lemma misa_wire_types : all (fun id => TE.vtyp id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == Fuint 64) misa_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_wire_frames : all (fun id => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) lo_module_0_stmts) misa_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_member st : List.In st misa_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -misa_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ misa_bounds Member).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma misa_pending st : List.In st misa_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (misa_member _ Member).
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ misa_filter Member).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma wire_type {choices phase previous inputs states} (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id misa_wires -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
Proof.
 move=> Member.
 have Initial := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ misa_wire_types Member.
 have FullOutside := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ misa_wire_frames Member.
 have Outside := DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.node_frame_pending id lo_module_0_stmts FullOutside.
 move/eqP: Initial => Initial.
 have Frame : TE.find id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = TE.find id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
 have Converted := type_find_congruence id _ _ Frame.
 by rewrite Converted Initial.
Qed.
Lemma alias_node {choices phase previous inputs states} (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source :
 List.In (@Snode VarOrder.T sink (@Eref VarOrder.T source)) misa_statements ->
 TE.vtyp source (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 ->
 TE.vtyp sink (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc sink (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Typ.
 have Node := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (misa_pending _ Member).
 have [Typed Value] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) sink _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Typed, Value.
 rewrite Typ in Typed, Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. split; assumption.
Qed.
Lemma delay_observed {choices phase previous inputs states} (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc (41912%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64 ->
 Store.acc (8535%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (41912%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Width.
 have Member21348 : List.In lo_module_0_stmt_21348 misa_statements.
 { cbn [misa_statements List.In]; tauto. }
 have [T42031 E42031] := alias_node view (42031%num) (41912%num) Member21348 (wire_type view (41912%num) (or_intror (or_introl Logic.eq_refl))).
 have Member21411 : List.In lo_module_0_stmt_21411 misa_statements.
 { cbn [misa_statements List.In]; tauto. }
 have E41660 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (41660%num) (42031%num) 64 (misa_pending _ Member21411) (wire_type view (41660%num) ltac:(cbn [misa_wires List.In]; tauto)).
 have Member21857 : List.In lo_module_0_stmt_21857 misa_statements.
 { cbn [misa_statements List.In]; tauto. }
 have E8253 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8253%num) (41660%num) 64 (misa_pending _ Member21857) (wire_type view (8253%num) ltac:(cbn [misa_wires List.In]; tauto)).
 have Member56240 : List.In lo_module_0_stmt_56240 misa_statements.
 { cbn [misa_statements List.In]; tauto. }
 have [T7759 E7759] := alias_node view (7759%num) (8253%num) Member56240 (wire_type view (8253%num) ltac:(cbn [misa_wires List.In]; tauto)).
 have Member56679 : List.In lo_module_0_stmt_56679 misa_statements.
 { cbn [misa_statements List.In]; tauto. }
 have E7760 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7760%num) (7759%num) 64 (misa_pending _ Member56679) (wire_type view (7760%num) ltac:(cbn [misa_wires List.In]; tauto)).
 have Member55822 : List.In lo_module_0_stmt_55822 misa_statements.
 { cbn [misa_statements List.In]; tauto. }
 have [T8534 E8534] := alias_node view (8534%num) (7760%num) Member55822 (wire_type view (7760%num) ltac:(cbn [misa_wires List.In]; tauto)).
 have Member55911 : List.In lo_module_0_stmt_55911 misa_statements.
 { cbn [misa_statements List.In]; tauto. }
 have E8535 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8535%num) (8534%num) 64 (misa_pending _ Member55911) (wire_type view (8535%num) ltac:(cbn [misa_wires List.In]; tauto)).
 rewrite E8535 E8534 E7760 E7759 E8253 E41660 E42031.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
 repeat rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width). reflexivity.
Qed.
Print Assumptions delay_observed.
(* Direct original-predicate bridge. The remaining history obligation is
   delayed DUT 41912 = reference combinational next-misa 9848 at enabled
   observation, not equality with current reference register 9697.
   Prepared during the tool rebuild; NOT YET COMPILED. *)
Lemma aligned_delay_predicate {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc (41912%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64 ->
 Store.acc (41912%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (9848%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc (8704%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 move=> Width Align.
 have Dut := delay_observed view Width.
 have Ref := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9017%num) (9848%num) 64
 (misa_pending lo_module_0_stmt_54487 ltac:(cbn [misa_statements List.In]; tauto))
 (wire_type view (9017%num) ltac:(cbn [misa_wires List.In]; tauto)).
 have RefWidth : size (Store.acc (9848%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
 { rewrite -Align. exact Width. }
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ RefWidth) in Ref.
 have Node := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8704%num) _
 (misa_pending lo_module_0_stmt_55518 ltac:(cbn [misa_statements List.In]; tauto)).
 have [_ Value] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (8704%num) _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite (wire_type view (8535%num) ltac:(cbn [misa_wires List.In]; tauto))
 (wire_type view (9017%num) ltac:(cbn [misa_wires List.In]; tauto))
 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Dut Ref Align in Value.
 rewrite unsigned_equality_reflexive in Value. exact Value.
Qed.
Print Assumptions aligned_delay_predicate.
End MisaRegisterObservation.
