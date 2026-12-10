(* Draft: prepared without compilation while root tool dependencies rebuild. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion X0ConnectionEquations.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone DUTAdd64SelectionTypes LoExpressionFacts.
Module MscratchRegisterObservation.
Strategy -100 [nut_pending nut_initial_known].
Definition mscratch_positions := [::21355;21418;21864;56247;56686;55829;55918;54494;55542].
Definition mscratch_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21355;lo_module_0_stmt_21418;lo_module_0_stmt_21864;lo_module_0_stmt_56247;lo_module_0_stmt_56686;lo_module_0_stmt_55829;lo_module_0_stmt_55918;lo_module_0_stmt_54494;lo_module_0_stmt_55542].
Lemma mscratch_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) mscratch_positions = mscratch_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_bounds : all (fun n => n < size lo_module_0_stmts) mscratch_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) mscratch_statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition mscratch_wires : seq VarOrder.T := [::41899%num;41900%num;41653%num;8246%num;7746%num;8521%num;9000%num].
Lemma mscratch_wire_types : all (fun id => TE.vtyp id (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == Fuint 64) mscratch_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_wire_frames : all (fun id => all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) lo_module_0_stmts) mscratch_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_member st : List.In st mscratch_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -mscratch_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mscratch_bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma mscratch_pending st : List.In st mscratch_statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (mscratch_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mscratch_filter Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma wire_type {choices phase previous inputs states} (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id mscratch_wires -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
Proof.
 move=> Member.
 have Initial := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mscratch_wire_types Member.
 have FullOutside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mscratch_wire_frames Member.
 have Outside := DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.node_frame_pending id lo_module_0_stmts FullOutside.
 move/eqP: Initial => Initial.
 have Frame : TE.find id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = TE.find id (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact (ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
 have Converted := type_find_congruence id _ _ Frame.
 by rewrite Converted Initial.
Qed.
Lemma alias_node {choices phase previous inputs states} (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source :
 List.In (@Snode VarOrder.T sink (@Eref VarOrder.T source)) mscratch_statements ->
 TE.vtyp source (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 ->
 TE.vtyp sink (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc source (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Typ.
 have Node := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (mscratch_pending _ Member).
 have [Typed Value] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) sink _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Typed, Value.
 rewrite Typ in Typed, Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. split; assumption.
Qed.
Lemma delay_observed {choices phase previous inputs states} (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc (41900%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64 ->
 Store.acc (8521%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (41900%num) (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Width.
 have Member21355 : List.In lo_module_0_stmt_21355 mscratch_statements.
 { cbn [mscratch_statements List.In]; tauto. }
 have [T42024 E42024] := alias_node view (42024%num) (41900%num) Member21355 (wire_type view (41900%num) (or_intror (or_introl Logic.eq_refl))).
 have Member21418 : List.In lo_module_0_stmt_21418 mscratch_statements.
 { cbn [mscratch_statements List.In]; tauto. }
 have E41653 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (41653%num) (42024%num) 64 (mscratch_pending _ Member21418) (wire_type view (41653%num) ltac:(cbn [mscratch_wires List.In]; tauto)).
 have Member21864 : List.In lo_module_0_stmt_21864 mscratch_statements.
 { cbn [mscratch_statements List.In]; tauto. }
 have E8246 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8246%num) (41653%num) 64 (mscratch_pending _ Member21864) (wire_type view (8246%num) ltac:(cbn [mscratch_wires List.In]; tauto)).
 have Member56247 : List.In lo_module_0_stmt_56247 mscratch_statements.
 { cbn [mscratch_statements List.In]; tauto. }
 have [T7745 E7745] := alias_node view (7745%num) (8246%num) Member56247 (wire_type view (8246%num) ltac:(cbn [mscratch_wires List.In]; tauto)).
 have Member56686 : List.In lo_module_0_stmt_56686 mscratch_statements.
 { cbn [mscratch_statements List.In]; tauto. }
 have E7746 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7746%num) (7745%num) 64 (mscratch_pending _ Member56686) (wire_type view (7746%num) ltac:(cbn [mscratch_wires List.In]; tauto)).
 have Member55829 : List.In lo_module_0_stmt_55829 mscratch_statements.
 { cbn [mscratch_statements List.In]; tauto. }
 have [T8520 E8520] := alias_node view (8520%num) (7746%num) Member55829 (wire_type view (7746%num) ltac:(cbn [mscratch_wires List.In]; tauto)).
 have Member55918 : List.In lo_module_0_stmt_55918 mscratch_statements.
 { cbn [mscratch_statements List.In]; tauto. }
 have E8521 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8521%num) (8520%num) 64 (mscratch_pending _ Member55918) (wire_type view (8521%num) ltac:(cbn [mscratch_wires List.In]; tauto)).
 rewrite E8521 E8520 E7746 E7745 E8246 E41653 E42024.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
 repeat rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width). reflexivity.
Qed.
Print Assumptions delay_observed.
(* Direct original-predicate bridge. The remaining history obligation is
   delayed DUT 41900 = reference combinational next-mscratch 9834 at enabled
   observation, not equality with current reference register 9683.
   Prepared during the tool rebuild; NOT YET COMPILED. *)
Lemma aligned_delay_predicate {choices phase previous inputs states}
 (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc (41900%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64 ->
 Store.acc (41900%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (9834%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc (8692%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 move=> Width Align.
 have Dut := delay_observed view Width.
 have Ref := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9000%num) (9834%num) 64
 (mscratch_pending lo_module_0_stmt_54494 ltac:(cbn [mscratch_statements List.In]; tauto))
 (wire_type view (9000%num) ltac:(cbn [mscratch_wires List.In]; tauto)).
 have RefWidth : size (Store.acc (9834%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
 { rewrite -Align. exact Width. }
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ RefWidth) in Ref.
 have Node := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8692%num) _
 (mscratch_pending lo_module_0_stmt_55542 ltac:(cbn [mscratch_statements List.In]; tauto)).
 have [_ Value] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (8692%num) _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite (wire_type view (8521%num) ltac:(cbn [mscratch_wires List.In]; tauto))
 (wire_type view (9000%num) ltac:(cbn [mscratch_wires List.In]; tauto))
 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Dut Ref Align in Value.
 rewrite unsigned_equality_reflexive in Value. exact Value.
Qed.
Print Assumptions aligned_delay_predicate.
End MscratchRegisterObservation.
