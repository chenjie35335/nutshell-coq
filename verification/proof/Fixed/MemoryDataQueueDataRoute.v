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
(* Port of DUTMemoryReportDataRoute. The two ConnectCheckerResult
   memory signals changed names. Their new concrete connections are
   checked along with the remapped statement positions. *)
Module MemoryDataQueueDataRoute.
Definition x0_pending_filter (st:LoCircuit.LoCircuit.stmt) := match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end.
Definition initial_check (kv:VarOrder.T * fgtyp) :=
 TE.vtyp kv.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2.
Definition positions := [::101635;101645;101655;101680;101681;102495;94497;93012;93334].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_101635;lo_module_0_stmt_101645;lo_module_0_stmt_101655;lo_module_0_stmt_101680;lo_module_0_stmt_101681;lo_module_0_stmt_102495;lo_module_0_stmt_94497;lo_module_0_stmt_93012;lo_module_0_stmt_93334].
Lemma rows : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n := size lo_module_0_stmts in all (fun i => i < n) positions.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(7%num,Fuint 64);(976%num,Fuint 64);(7681%num,Fuint 64);(9040%num,Fuint 64)].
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
Theorem active_report_data {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 1808%num(ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 13%num(ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 11%num(ActualRegisterLane.lane_store view))=false ->
 Store.acc 9040%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7%num(ActualRegisterLane.lane_store view)).
Proof.
 move=> Response NotRead Write.
 have T7:TE.vtyp 7%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T976:TE.vtyp 976%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7681:TE.vtyp 7681%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T9040:TE.vtyp 9040%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have [T1821 E1821]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1821%num _ (ActualFlatEdgeView.view_nodes view 1821%num (@Emux VarOrder.T (@Eref VarOrder.T (11%num)) (@Eref VarOrder.T (7%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1821.
 rewrite ?T7 ?T976 ?T7681 ?T9040 in T1821. cbn in T1821.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1821.
 cbn[LoFirrtl.type_of_fexpr]in E1821. rewrite ?T7 ?T976 ?T7681 ?T9040 in E1821.
 have [T1809 E1809]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1809%num _ (ActualFlatEdgeView.view_nodes view 1809%num (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (1821%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1809.
 rewrite ?T7 ?T976 ?T7681 ?T9040 ?T1821 in T1809. cbn in T1809.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1809.
 cbn[LoFirrtl.type_of_fexpr]in E1809. rewrite ?T7 ?T976 ?T7681 ?T9040 ?T1821 in E1809.
 have [T1785 E1785]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1785%num _ (ActualFlatEdgeView.view_nodes view 1785%num (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1809%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1785.
 rewrite ?T7 ?T976 ?T7681 ?T9040 ?T1821 ?T1809 in T1785. cbn in T1785.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1785.
 cbn[LoFirrtl.type_of_fexpr]in E1785. rewrite ?T7 ?T976 ?T7681 ?T9040 ?T1821 ?T1809 in E1785.
 have [T1784 E1784]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1784%num _ (ActualFlatEdgeView.view_nodes view 1784%num (@Eref VarOrder.T (1785%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1784.
 rewrite ?T7 ?T976 ?T7681 ?T9040 ?T1821 ?T1809 ?T1785 in T1784. cbn in T1784.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1784.
 cbn[LoFirrtl.type_of_fexpr]in E1784. rewrite ?T7 ?T976 ?T7681 ?T9040 ?T1821 ?T1809 ?T1785 in E1784.
 have [T975 E975]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 975%num _ (ActualFlatEdgeView.view_nodes view 975%num (@Eref VarOrder.T (1784%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T975.
 rewrite ?T7 ?T976 ?T7681 ?T9040 ?T1821 ?T1809 ?T1785 ?T1784 in T975. cbn in T975.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E975.
 cbn[LoFirrtl.type_of_fexpr]in E975. rewrite ?T7 ?T976 ?T7681 ?T9040 ?T1821 ?T1809 ?T1785 ?T1784 in E975.
 have E976:=reference view 976%num 975%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E7681:=reference view 7681%num 976%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T9039 E9039]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 9039%num _ (ActualFlatEdgeView.view_nodes view 9039%num (@Eref VarOrder.T (7681%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T9039.
 rewrite ?T7 ?T976 ?T7681 ?T9040 ?T1821 ?T1809 ?T1785 ?T1784 ?T975 in T9039. cbn in T9039.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E9039.
 cbn[LoFirrtl.type_of_fexpr]in E9039. rewrite ?T7 ?T976 ?T7681 ?T9040 ?T1821 ?T1809 ?T1785 ?T1784 ?T975 in E9039.
 have E9040:=reference view 9040%num 9039%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 rewrite ?E9040 ?E9039 ?E7681 ?E976 ?E975 ?E1784 ?E1785 ?E1809 ?E1821.
 rewrite Response NotRead Write.
 cbn -[firrtl.LoCircuit.LoCircuit.fit zext]. rewrite ?zext0 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions active_report_data.
End MemoryDataQueueDataRoute.
