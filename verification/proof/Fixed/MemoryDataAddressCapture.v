From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
(* The DUT side of the width path is ported from DUTMemoryReport
   Bindings, Cone and Capture. The request payload and both
   selectors are unchanged. All statement positions are freshly checked. *)
Module MemoryDataAddressCapture.
Module Bindings.



Strategy -100 [nut_pending nut_initial_known].
Inductive lane := Address | Data.
Definition reg (l:lane) : VarOrder.T := match l with Address=>9%num | Data=>7%num end.
Definition width (l:lane) : nat := match l with Address=>39 | Data=>64 end.
Definition clock (l:lane) : VarOrder.T := 60%num.
Definition next_node (l:lane) : VarOrder.T := match l with Address=>8%num | Data=>6%num end.
Definition drive_body (l:lane) := match l with
 | Address => @Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Econst VarOrder.T (Fuint 39) (zeros 39)) (@Eref VarOrder.T (8%num))
 | Data => @Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (6%num)) end.
Definition decl_position (l:lane) : nat := match l with Address=>101587 | Data=>101588 end.
Definition decl_prefix (l:lane) := take (decl_position l) lo_module_0_stmts.
Definition decl_suffix (l:lane) := drop (decl_position l).+1 lo_module_0_stmts.
Definition drive_position (l:lane) : nat := match l with Address=>102876 | Data=>102877 end.
Definition drive_prefix (l:lane) := take (drive_position l) lo_module_0_stmts.
Definition drive_suffix (l:lane) := drop (drive_position l).+1 lo_module_0_stmts.
Lemma decl_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (decl_position l) =
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) (width l) (clock l)).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (drive_position l) =
 @Sfcnct VarOrder.T (reg l) (drive_body l).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_bound l : decl_position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_bound l : drive_position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_split l : lo_module_0_stmts = decl_prefix l ++
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) (width l) (clock l)) :: decl_suffix l.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (decl_bound l)) (decl_nth l). reflexivity. Qed.
Lemma drive_split l : lo_module_0_stmts = drive_prefix l ++
 @Sfcnct VarOrder.T (reg l) (drive_body l) :: drive_suffix l.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (drive_bound l)) (drive_nth l). reflexivity. Qed.
Lemma reg_member l : reg l \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_before l : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg l)) (decl_prefix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_after l : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg l)) (decl_suffix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_after l : all (register_outside (reg l)) (drive_suffix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Print Assumptions drive_split.
End Bindings.

Module Cone.
Definition initial_check (kv:VarOrder.T * fgtyp) :=
 TE.vtyp kv.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2.
Definition x0_pending_filter (st:LoCircuit.LoCircuit.stmt) := match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end.
Definition wires : seq (VarOrder.T * fgtyp) := [::(9%num,Fuint 39);(7%num,Fuint 64);(103%num,Fuint 39);(95%num,Fuint 64)].
Lemma initial_types : all initial_check wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside_full : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) wires = true.
Proof. vm_compute. reflexivity. Qed.
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_101602;lo_module_0_stmt_101603;lo_module_0_stmt_101621].
Definition positions : seq nat := [::101602;101603;101621].
Lemma selected_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds : all (fun i=>i<size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter : all x0_pending_filter statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma member_pending st : List.In st statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Member' := Member. rewrite <- selected_slice in Member'.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + intros i In. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Member'.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Ltac member := apply member_pending; cbn [statements List.In]; tauto.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In (identifier,Fuint width) wires -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ outside_full Member.
 cbn [initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.lane_type_from_frame view identifier _ Initial Outside).
Qed.
End Cone.
Module Capture.



Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Ltac report_member := apply Cone.member_pending;
 cbn [Cone.statements List.In]; tauto.
Ltac report_type := apply Cone.wire_type;
 cbn [Cone.wires List.In]; tauto.
Theorem capture_nodes choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let s := firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view) in
 TE.vtyp (8%num) (ActualFlatEdgeView.view_types view)=Fuint 39 /\
 TE.vtyp (6%num) (ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (8%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (9%num) s else Store.acc (103%num) s)
 else Store.acc (103%num) s) /\
 Store.acc (6%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (if is_zero (Store.acc (1852%num) s) then Store.acc (7%num) s else Store.acc (95%num) s).
Proof.
 cbn zeta.
 have T9: TE.vtyp (9%num) (ActualFlatEdgeView.view_types view)=Fuint 39 by report_type.
 have T7: TE.vtyp (7%num) (ActualFlatEdgeView.view_types view)=Fuint 64 by report_type.
 have T103: TE.vtyp (103%num) (ActualFlatEdgeView.view_types view)=Fuint 39 by report_type.
 have T95: TE.vtyp (95%num) (ActualFlatEdgeView.view_types view)=Fuint 64 by report_type.
 have [T1836 E1836] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1836%num) (@Emux VarOrder.T (@Eref VarOrder.T (1852%num)) (@Eref VarOrder.T (103%num)) (@Eref VarOrder.T (9%num))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1836.
 rewrite ?T9 ?T7 ?T103 ?T95 in T1836.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E1836.
 cbn [LoFirrtl.type_of_fexpr] in E1836.
 rewrite ?T9 ?T7 ?T103 ?T95 in E1836.
 cbn in T1836.
 cbn [Nat.max] in E1836.
 rewrite ?subnn ?zext0 in E1836.
 have [T6 E6] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (6%num) (@Emux VarOrder.T (@Eref VarOrder.T (1852%num)) (@Eref VarOrder.T (95%num)) (@Eref VarOrder.T (7%num))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6.
 rewrite ?T9 ?T7 ?T103 ?T95 ?T1836 in T6.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E6.
 cbn [LoFirrtl.type_of_fexpr] in E6.
 rewrite ?T9 ?T7 ?T103 ?T95 ?T1836 in E6.
 cbn in T6.
 cbn [Nat.max] in E6.
 rewrite ?subnn ?zext0 in E6.
 have [T8 E8] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (8%num) (@Emux VarOrder.T (@Eref VarOrder.T (1835%num)) (@Eref VarOrder.T (103%num)) (@Eref VarOrder.T (1836%num))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T8.
 rewrite ?T9 ?T7 ?T103 ?T95 ?T1836 ?T6 in T8.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E8.
 cbn [LoFirrtl.type_of_fexpr] in E8.
 rewrite ?T9 ?T7 ?T103 ?T95 ?T1836 ?T6 in E8.
 cbn in T8.
 cbn [Nat.max] in E8.
 rewrite ?subnn ?zext0 in E8.
 rewrite E1836 in E8.
 destruct (is_zero (Store.acc (1835%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))));
 destruct (is_zero (Store.acc (1852%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))));
 cbn in E8,E6; rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E8; repeat split; assumption.
Qed.
Print Assumptions capture_nodes.
Theorem next_from_node {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) l :
 TE.vtyp (Bindings.next_node l) (ActualFlatEdgeView.view_types view)=Fuint (Bindings.width l) ->
 is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)))=true ->
 Store.acc (Bindings.reg l) (firrtl.LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint (Bindings.width l))
 (Store.acc (Bindings.next_node l) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))).
Proof.
 move=> Typ Normal.
 have [word [Value Next]] := ActualRegisterLane.lane_driver_value view
 (Bindings.reg l)
 (Bindings.width l)
 (Bindings.clock l)
 (Bindings.decl_prefix l)
 (Bindings.decl_suffix l)
 (Bindings.drive_prefix l)
 (Bindings.drive_suffix l)
 (Bindings.drive_body l)
 (Bindings.decl_split l)
 (Bindings.drive_split l)
 (Bindings.reg_member l)
 (Bindings.decl_before l)
 (Bindings.decl_after l)
 (Bindings.drive_after l).
 cbn [ActualRegisterLane.lane_store] in Value.
 destruct l; cbn [Bindings.next_node Bindings.width] in Typ;
 cbn [Bindings.drive_body
 LoFormalExpr.LoFormalExpr.formal_value LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr] in Value;
 rewrite Typ Normal in Value; cbn in Value;
 inversion Value; subst word; rewrite zext0 in Next; exact Next.
Qed.
Print Assumptions next_from_node.


Theorem actual_payload_capture {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)))=true ->
 let s := firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view) in
 Store.acc (9%num) (firrtl.LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (9%num) s else Store.acc (103%num) s)
 else Store.acc (103%num) s) /\
 Store.acc (7%num) (firrtl.LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (if is_zero (Store.acc (1852%num) s) then Store.acc (7%num) s else Store.acc (95%num) s).
Proof.
 move=> Normal. cbn zeta.
 have [Ta [Td [Ea Ed]]] := capture_nodes choices phase previous inputs states view.
 have Na := next_from_node view Bindings.Address Ta Normal.
 have Nd := next_from_node view Bindings.Data Td Normal.
 cbn [Bindings.reg Bindings.width Bindings.next_node] in Na,Nd.
 rewrite Ea ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Na. rewrite Ed ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Nd. split; assumption.
Qed.
Print Assumptions actual_payload_capture.
End Capture.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets
 9%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
End MemoryDataAddressCapture.
