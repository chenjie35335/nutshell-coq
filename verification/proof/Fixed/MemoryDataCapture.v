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
(* The DUT side of the width path is ported from DUTMemoryReportWidth
   Bindings, Cone, Map, Capture and Edge. The request size and both
   selectors are unchanged. All statement positions are freshly checked. *)
Module MemoryDataCapture.
Module Bindings.



Strategy -100 [nut_pending nut_initial_known].
Inductive lane := Width.
Definition reg (l:lane) : VarOrder.T := 5%num.
Definition width (l:lane) : nat := 7.
Definition clock (l:lane) : VarOrder.T := 60%num.
Definition next_node (l:lane) : VarOrder.T := 4%num.
Definition drive_body (l:lane) := @Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Econst VarOrder.T (Fuint 7) (zeros 7)) (@Eref VarOrder.T (4%num)).
Definition decl_position (l:lane) : nat := 101589.
Definition decl_prefix (l:lane) := take (decl_position l) lo_module_0_stmts.
Definition decl_suffix (l:lane) := drop (decl_position l).+1 lo_module_0_stmts.
Definition drive_position (l:lane) : nat := 102878.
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
Definition wires : seq (VarOrder.T * fgtyp) := [::(5%num,Fuint 7);(101%num,Fuint 3)].
Lemma initial_types : all initial_check wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside_full : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) wires = true.
Proof. vm_compute. reflexivity. Qed.
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_101592;lo_module_0_stmt_101593;lo_module_0_stmt_101594;lo_module_0_stmt_101595;lo_module_0_stmt_101596;lo_module_0_stmt_101597;lo_module_0_stmt_101598;lo_module_0_stmt_101599;lo_module_0_stmt_101604;lo_module_0_stmt_101611;lo_module_0_stmt_101612;lo_module_0_stmt_101613;lo_module_0_stmt_101614;lo_module_0_stmt_101615;lo_module_0_stmt_101616;lo_module_0_stmt_101617;lo_module_0_stmt_101618;lo_module_0_stmt_101622].
Definition positions : seq nat := [::101592;101593;101594;101595;101596;101597;101598;101599;101604;101611;101612;101613;101614;101615;101616;101617;101618;101622].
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
Module Map.

Definition bits_width (a b:bool) : nat := if b then (if a then 64 else 32) else (if a then 16 else 8).
Definition frontier (a b:bool) : seq (VarOrder.T*(fgtyp*bits)) := [::(101%num,(Fuint 3,[::a;b;false]))].
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_101598;lo_module_0_stmt_101596;lo_module_0_stmt_101594;lo_module_0_stmt_101592;lo_module_0_stmt_101593;lo_module_0_stmt_101595;lo_module_0_stmt_101597;lo_module_0_stmt_101599;lo_module_0_stmt_101617;lo_module_0_stmt_101615;lo_module_0_stmt_101613;lo_module_0_stmt_101611;lo_module_0_stmt_101612;lo_module_0_stmt_101614;lo_module_0_stmt_101616;lo_module_0_stmt_101618].
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma included : List.Forall (fun st=>List.In st Cone.statements) nodes.
Proof. unfold nodes. repeat (apply List.Forall_cons;[cbn [Cone.statements List.In];tauto|]). constructor. Qed.
Lemma certificate_1851 a b : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target
 (1851%num) (Fuint 7) (from_nat 7 (bits_width a b))
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier a b) nodes)=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Lemma certificate_1834 a b : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target
 (1834%num) (Fuint 7) (from_nat 7 (bits_width a b))
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier a b) nodes)=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids.
Theorem actual_width_maps {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) a b :
 Store.acc (101%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))=[::a;b;false] ->
 Store.acc (1851%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))=from_nat 7 (bits_width a b) /\
 Store.acc (1834%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))=from_nat 7 (bits_width a b).
Proof.
 move=> Size.
 have Frontiers:ValueFlowCertificates.ValueFlowCertificates.frontier_facts
 (ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) (frontier a b).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
   constructor; last constructor. split; last exact Size.
   apply Cone.wire_type;
   cbn [Cone.wires List.In];tauto. }
 have Equations:List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))) nodes.
 { apply List.Forall_forall. move=> st Member.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags Member.
   have Included:=(proj1 (List.Forall_forall _ _) included) st Member.
   have Pending:=Cone.member_pending _ Included.
   destruct st; try discriminate Tag. exact (ActualFlatEdgeView.view_nodes view _ _ Pending). }
 split.
 - exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) Frontiers Equations (certificate_1851 a b))).
 - exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) Frontiers Equations (certificate_1834 a b))).
Qed.
Print Assumptions actual_width_maps.
End Map.
Module Capture.



Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Ltac report_member := apply Cone.member_pending;
 cbn [Cone.statements List.In]; tauto.
Ltac report_type := apply Cone.wire_type;
 cbn [Cone.wires List.In]; tauto.
Theorem capture_nodes choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let s := firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view) in
 TE.vtyp (4%num) (ActualFlatEdgeView.view_types view)=Fuint 7 /\
 Store.acc (4%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (5%num) s else Store.acc (1851%num) s)
 else Store.acc (1834%num) s).
Proof.
 cbn zeta.
 have T5: TE.vtyp (5%num) (ActualFlatEdgeView.view_types view)=Fuint 7 by report_type.
 have T101: TE.vtyp (101%num) (ActualFlatEdgeView.view_types view)=Fuint 3 by report_type.
 have [T1859 E1859] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1859%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1859.
 rewrite ?T5 ?T101 in T1859.
 cbn in T1859.
 have [T1857 E1857] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1857%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1859%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 1) [:: false]))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1857.
 rewrite ?T5 ?T101 ?T1859 in T1857.
 cbn in T1857.
 have [T1858 E1858] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1858%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1858.
 rewrite ?T5 ?T101 ?T1859 ?T1857 in T1858.
 cbn in T1858.
 have [T1855 E1855] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1855%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1858%num)) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (1857%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1855.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 in T1855.
 cbn in T1855.
 have [T1856 E1856] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1856%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1856.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 in T1856.
 cbn in T1856.
 have [T1853 E1853] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1853%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1856%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Eref VarOrder.T (1855%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1853.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 in T1853.
 cbn in T1853.
 have [T1854 E1854] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1854%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1854.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 in T1854.
 cbn in T1854.
 have [T1851 E1851] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1851%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1854%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Eref VarOrder.T (1853%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1851.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 in T1851.
 cbn in T1851.
 have [T1845 E1845] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1845%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1845.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 in T1845.
 cbn in T1845.
 have [T1843 E1843] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1843%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1845%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 1) [:: false]))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1843.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 in T1843.
 cbn in T1843.
 have [T1844 E1844] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1844%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1844.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 in T1844.
 cbn in T1844.
 have [T1841 E1841] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1841%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1844%num)) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (1843%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1841.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 in T1841.
 cbn in T1841.
 have [T1842 E1842] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1842%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1842.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 in T1842.
 cbn in T1842.
 have [T1839 E1839] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1839%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1842%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Eref VarOrder.T (1841%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1839.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 in T1839.
 cbn in T1839.
 have [T1840 E1840] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1840%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1840.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 in T1840.
 cbn in T1840.
 have [T1834 E1834] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1834%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1840%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Eref VarOrder.T (1839%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1834.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 ?T1840 in T1834.
 cbn in T1834.
 have [T1833 E1833] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (1833%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1852%num)) (@Eref VarOrder.T (1851%num)) (@Eref VarOrder.T (5%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1833.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 ?T1840 ?T1834 in T1833.
 cbn in T1833.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E1833.
 cbn [LoFirrtl.type_of_fexpr] in E1833.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 ?T1840 ?T1834 in E1833.
 cbn [Nat.max] in E1833.
 rewrite ?subnn ?zext0 in E1833.
 have [T4 E4] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.view_nodes view (4%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1835%num)) (@Eref VarOrder.T (1834%num)) (@Eref VarOrder.T (1833%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T4.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 ?T1840 ?T1834 ?T1833 in T4.
 cbn in T4.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E4.
 cbn [LoFirrtl.type_of_fexpr] in E4.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 ?T1840 ?T1834 ?T1833 in E4.
 cbn [Nat.max] in E4.
 rewrite ?subnn ?zext0 in E4.
 rewrite E1833 in E4.
 destruct (is_zero (Store.acc (1835%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))));
 destruct (is_zero (Store.acc (1852%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))));
 cbn in E4; rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E4; split; assumption.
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


Theorem actual_width_capture {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)))=true ->
 let s := firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view) in
 Store.acc (5%num) (firrtl.LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (5%num) s else Store.acc (1851%num) s)
 else Store.acc (1834%num) s).
Proof.
 move=> Normal. cbn zeta.
 have [T E] := capture_nodes choices phase previous inputs states view.
 have N := next_from_node view Bindings.Width T Normal.
 cbn [Bindings.reg Bindings.width Bindings.next_node] in N.
 rewrite E ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in N. exact N.
Qed.
Print Assumptions actual_width_capture.
End Capture.
Module Edge.



Lemma pending_frame l : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets
 (Bindings.reg l)) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. destruct l; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma current_carry choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 Store.acc (Bindings.reg l) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state after)) =
 Store.acc (Bindings.reg l) (firrtl.LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state before)).
Proof.
 have Carry := ActualRegisterLane.lane_current_carry after
 (Bindings.reg l) (Bindings.width l)
 (Bindings.clock l)
 (Bindings.decl_prefix l)
 (Bindings.decl_suffix l)
 (ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.view_root before)
 (Bindings.decl_split l)
 (Bindings.decl_after l) (pending_frame l).
 exact Carry.
Qed.
Theorem successful_width_edge choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state before)))=true ->
 let s := firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state before) in
 Store.acc (5%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state after)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (5%num) s else Store.acc (1851%num) s)
 else Store.acc (1834%num) s).
Proof.
 move=> Normal. cbn zeta.
 rewrite (current_carry _ _ _ _ _ _ _ _ before after Bindings.Width).
 exact (Capture.actual_width_capture before Normal).
Qed.
Print Assumptions successful_width_edge.
End Edge.
End MemoryDataCapture.
