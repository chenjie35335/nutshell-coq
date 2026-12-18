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
(* Port of DUTMemoryReportWidthRoute. The two ConnectCheckerResult
   memory signals changed names. Their new concrete connections are
   checked along with the remapped statement positions. *)
Module MemoryDataWidthRoute.
Definition x0_pending_filter (st:LoCircuit.LoCircuit.stmt) := match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end.
Definition initial_check (kv:VarOrder.T * fgtyp) :=
 TE.vtyp kv.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2.
Definition positions := [::101636;101641;101646;101651;101656;101670;101671;101678;101679;102490;102494;94492;94496;93007;93011;93329;93333].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_101636;lo_module_0_stmt_101641;lo_module_0_stmt_101646;lo_module_0_stmt_101651;lo_module_0_stmt_101656;lo_module_0_stmt_101670;lo_module_0_stmt_101671;lo_module_0_stmt_101678;lo_module_0_stmt_101679;lo_module_0_stmt_102490;lo_module_0_stmt_102494;lo_module_0_stmt_94492;lo_module_0_stmt_94496;lo_module_0_stmt_93007;lo_module_0_stmt_93011;lo_module_0_stmt_93329;lo_module_0_stmt_93333].
Lemma rows : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n := size lo_module_0_stmts in all (fun i => i < n) positions.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(5%num,Fuint 7);(986%num,Fuint 7);(978%num,Fuint 7);(7686%num,Fuint 7);(7682%num,Fuint 7);(9050%num,Fuint 7);(9042%num,Fuint 7)].
Lemma pending_filters : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types : all initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -rows. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds H).
Qed.
Lemma statement_pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. have Full:=member st Member.
 have Kept:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filters Member.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; [exact Full|exact Kept].
Qed.
Print Assumptions field_type.
Print Assumptions statement_pending.





Ltac member := apply statement_pending;cbn [statements List.In];tauto.
Ltac typed := apply field_type;cbn [typed_fields List.In];tauto.
Lemma reference {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) statements ->
 List.In (sink,Fuint width) typed_fields ->
 Store.acc sink (ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint width)(Store.acc source (ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Typ. exact (ActualRegisterLane.lane_reference_connection view sink source width (statement_pending _ Member) (field_type view _ _ Typ)).
Qed.
Theorem active_report_widths {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (1808%num)(ActualRegisterLane.lane_store view))=false ->
 (is_zero(Store.acc (13%num)(ActualRegisterLane.lane_store view))=false ->
 Store.acc (9050%num)(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (5%num)(ActualRegisterLane.lane_store view))) /\
 (is_zero(Store.acc (13%num)(ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc (11%num)(ActualRegisterLane.lane_store view))=false ->
 Store.acc (9042%num)(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (5%num)(ActualRegisterLane.lane_store view))).
Proof.
 move=> Response.
 have T5:TE.vtyp (5%num)(ActualFlatEdgeView.view_types view)=Fuint 7 by typed.
 have T986:TE.vtyp (986%num)(ActualFlatEdgeView.view_types view)=Fuint 7 by typed.
 have T978:TE.vtyp (978%num)(ActualFlatEdgeView.view_types view)=Fuint 7 by typed.
 have T7686:TE.vtyp (7686%num)(ActualFlatEdgeView.view_types view)=Fuint 7 by typed.
 have T7682:TE.vtyp (7682%num)(ActualFlatEdgeView.view_types view)=Fuint 7 by typed.
 have T9050:TE.vtyp (9050%num)(ActualFlatEdgeView.view_types view)=Fuint 7 by typed.
 have T9042:TE.vtyp (9042%num)(ActualFlatEdgeView.view_types view)=Fuint 7 by typed.
 have [T1820 E1820]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (1820%num) _ (ActualFlatEdgeView.view_nodes view (1820%num) (@Emux VarOrder.T (@Eref VarOrder.T (11%num)) (@Eref VarOrder.T (5%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1820.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 in T1820.
 cbn in T1820.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1820.
 cbn [LoFirrtl.type_of_fexpr] in E1820.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 in E1820.
 have [T1814 E1814]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (1814%num) _ (ActualFlatEdgeView.view_nodes view (1814%num) (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Eref VarOrder.T (5%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1814.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 in T1814.
 cbn in T1814.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1814.
 cbn [LoFirrtl.type_of_fexpr] in E1814.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 in E1814.
 have [T1807 E1807]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (1807%num) _ (ActualFlatEdgeView.view_nodes view (1807%num) (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (1820%num))) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1807.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 in T1807.
 cbn in T1807.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1807.
 cbn [LoFirrtl.type_of_fexpr] in E1807.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 in E1807.
 have [T1795 E1795]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (1795%num) _ (ActualFlatEdgeView.view_nodes view (1795%num) (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1814%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1795.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 in T1795.
 cbn in T1795.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1795.
 cbn [LoFirrtl.type_of_fexpr] in E1795.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 in E1795.
 have [T1787 E1787]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (1787%num) _ (ActualFlatEdgeView.view_nodes view (1787%num) (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1807%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1787.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 in T1787.
 cbn in T1787.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1787.
 cbn [LoFirrtl.type_of_fexpr] in E1787.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 in E1787.
 have [T1794 E1794]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (1794%num) _ (ActualFlatEdgeView.view_nodes view (1794%num) (@Eref VarOrder.T (1795%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1794.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 in T1794.
 cbn in T1794.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1794.
 cbn [LoFirrtl.type_of_fexpr] in E1794.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 in E1794.
 have [T985 E985]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (985%num) _ (ActualFlatEdgeView.view_nodes view (985%num) (@Eref VarOrder.T (1794%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T985.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 ?T1794 in T985.
 cbn in T985.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E985.
 cbn [LoFirrtl.type_of_fexpr] in E985.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 ?T1794 in E985.
 have [T1786 E1786]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (1786%num) _ (ActualFlatEdgeView.view_nodes view (1786%num) (@Eref VarOrder.T (1787%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1786.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 ?T1794 ?T985 in T1786.
 cbn in T1786.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1786.
 cbn [LoFirrtl.type_of_fexpr] in E1786.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 ?T1794 ?T985 in E1786.
 have [T977 E977]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (977%num) _ (ActualFlatEdgeView.view_nodes view (977%num) (@Eref VarOrder.T (1786%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T977.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 ?T1794 ?T985 ?T1786 in T977.
 cbn in T977.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E977.
 cbn [LoFirrtl.type_of_fexpr] in E977.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 ?T1794 ?T985 ?T1786 in E977.
 have E986:=reference view (986%num) (985%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have E978:=reference view (978%num) (977%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have E7686:=reference view (7686%num) (986%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have E7682:=reference view (7682%num) (978%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have [T9049 E9049]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (9049%num) _ (ActualFlatEdgeView.view_nodes view (9049%num) (@Eref VarOrder.T (7686%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T9049.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 ?T1794 ?T985 ?T1786 ?T977 in T9049.
 cbn in T9049.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E9049.
 cbn [LoFirrtl.type_of_fexpr] in E9049.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 ?T1794 ?T985 ?T1786 ?T977 in E9049.
 have [T9041 E9041]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (9041%num) _ (ActualFlatEdgeView.view_nodes view (9041%num) (@Eref VarOrder.T (7682%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T9041.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 ?T1794 ?T985 ?T1786 ?T977 ?T9049 in T9041.
 cbn in T9041.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E9041.
 cbn [LoFirrtl.type_of_fexpr] in E9041.
 rewrite ?T5 ?T986 ?T978 ?T7686 ?T7682 ?T9050 ?T9042 ?T1820 ?T1814 ?T1807 ?T1795 ?T1787 ?T1794 ?T985 ?T1786 ?T977 ?T9049 in E9041.
 have E9050:=reference view (9050%num) (9049%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have E9042:=reference view (9042%num) (9041%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 split.
 - move=> Read.
   rewrite ?E9042 ?E9050 ?E9041 ?E9049 ?E7682 ?E7686 ?E978 ?E986 ?E977 ?E1786 ?E985 ?E1794 ?E1787 ?E1795 ?E1807 ?E1814 ?E1820.
   rewrite Response Read .
   cbn -[firrtl.LoCircuit.LoCircuit.fit zext]. rewrite ?zext0 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - move=> NotRead Write.
   rewrite ?E9042 ?E9050 ?E9041 ?E9049 ?E7682 ?E7686 ?E978 ?E986 ?E977 ?E1786 ?E985 ?E1794 ?E1787 ?E1795 ?E1807 ?E1814 ?E1820.
   rewrite Response NotRead Write .
   cbn -[firrtl.LoCircuit.LoCircuit.fit zext]. rewrite ?zext0 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions active_report_widths.
End MemoryDataWidthRoute.
