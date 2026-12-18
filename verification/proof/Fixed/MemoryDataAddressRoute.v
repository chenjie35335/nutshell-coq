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
(* Port of DUTMemoryReportAddressRoute. The two ConnectCheckerResult
   memory signals changed names. Their new concrete connections are
   checked along with the remapped statement positions. *)
Module MemoryDataAddressRoute.
Definition x0_pending_filter (st:LoCircuit.LoCircuit.stmt) := match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end.
Definition initial_check (kv:VarOrder.T * fgtyp) :=
 TE.vtyp kv.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2.
Definition positions := [::101628;101629;101630;101631;101634;101644;101654;101676;101677;102493;94495;93010;93332;101624;101625;101626;101627;101639;101649;101668;101669;102489;94491;93006;93328].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_101628;lo_module_0_stmt_101629;lo_module_0_stmt_101630;lo_module_0_stmt_101631;lo_module_0_stmt_101634;lo_module_0_stmt_101644;lo_module_0_stmt_101654;lo_module_0_stmt_101676;lo_module_0_stmt_101677;lo_module_0_stmt_102493;lo_module_0_stmt_94495;lo_module_0_stmt_93010;lo_module_0_stmt_93332;lo_module_0_stmt_101624;lo_module_0_stmt_101625;lo_module_0_stmt_101626;lo_module_0_stmt_101627;lo_module_0_stmt_101639;lo_module_0_stmt_101649;lo_module_0_stmt_101668;lo_module_0_stmt_101669;lo_module_0_stmt_102489;lo_module_0_stmt_94491;lo_module_0_stmt_93006;lo_module_0_stmt_93328].
Lemma rows : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n := size lo_module_0_stmts in all (fun i => i < n) positions.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(9%num,Fuint 39);(980%num,Fuint 64);(7683%num,Fuint 64);(9044%num,Fuint 64);(988%num,Fuint 64);(7687%num,Fuint 64);(9052%num,Fuint 64)].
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
Lemma unary_ref op source store te :
 firrtl.LoCircuit.LoCircuit.value(@Eprim_unop VarOrder.T op(@Eref VarOrder.T source))store te=
 LoFirrtl.eunop_op op(TE.vtyp source te)(Store.acc source store).
Proof. reflexivity. Qed.
Lemma singleton_extract word : size word= 1 ->extract 0 0 word=word.
Proof. move=>Width. change(high 1(low 1 word)=word). by rewrite -Width low_size high_size. Qed.
Lemma sign_extract_fit word:
 firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 38 38 word)))=extract 38 38 word.
Proof.
 have Width:size(extract 38 38 word)= 1 by rewrite size_extract.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)(singleton_extract _ Width).
 exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
Qed.
Lemma sign_prefix word:
 firrtl.LoCircuit.LoCircuit.fit(Fuint 25)(if ~~is_zero(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 38 38 word))))then ones 25 else zeros 25)=
 if is_zero(extract 38 38 word)then zeros 25 else ones 25.
Proof. rewrite sign_extract_fit. case:(is_zero(extract 38 38 word));reflexivity. Qed.
Definition address_format word := firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(word ++ (if is_zero(extract 38 38 word)then zeros 25 else ones 25)).
Theorem active_store_address {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 1808%num(ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 13%num(ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 11%num(ActualRegisterLane.lane_store view))=false ->
 Store.acc 9044%num(ActualRegisterLane.lane_store view)=address_format(Store.acc 9%num(ActualRegisterLane.lane_store view)).
Proof.
 move=> Response Read Write.
 have T9:TE.vtyp 9%num(ActualFlatEdgeView.view_types view)=Fuint 39 by typed.
 have T980:TE.vtyp 980%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7683:TE.vtyp 7683%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T9044:TE.vtyp 9044%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T988:TE.vtyp 988%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7687:TE.vtyp 7687%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T9052:TE.vtyp 9052%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have [T1829 E1829]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1829%num _ (ActualFlatEdgeView.view_nodes view 1829%num (@Eprim_unop VarOrder.T (Uextr 38 38) (@Eref VarOrder.T (9%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1829.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 in T1829. cbn in T1829.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1829.
 cbn[LoFirrtl.type_of_fexpr]in E1829. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 in E1829.
 have [T1828 E1828]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1828%num _ (ActualFlatEdgeView.view_nodes view 1828%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (1829%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1828.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 in T1828. cbn in T1828.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1828.
 cbn[LoFirrtl.type_of_fexpr]in E1828. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 in E1828.
 have [T1827 E1827]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1827%num _ (ActualFlatEdgeView.view_nodes view 1827%num (@Emux VarOrder.T (@Eref VarOrder.T (1828%num)) (@Econst VarOrder.T (Fuint 25) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 25) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1827.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 in T1827. cbn in T1827.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1827.
 cbn[LoFirrtl.type_of_fexpr]in E1827. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 in E1827.
 have [T1826 E1826]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1826%num _ (ActualFlatEdgeView.view_nodes view 1826%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (1827%num)) (@Eref VarOrder.T (9%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1826.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 in T1826. cbn in T1826.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1826.
 cbn[LoFirrtl.type_of_fexpr]in E1826. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 in E1826.
 have [T1822 E1822]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1822%num _ (ActualFlatEdgeView.view_nodes view 1822%num (@Emux VarOrder.T (@Eref VarOrder.T (11%num)) (@Eref VarOrder.T (1826%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1822.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 in T1822. cbn in T1822.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1822.
 cbn[LoFirrtl.type_of_fexpr]in E1822. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 in E1822.
 have [T1810 E1810]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1810%num _ (ActualFlatEdgeView.view_nodes view 1810%num (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (1822%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1810.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 in T1810. cbn in T1810.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1810.
 cbn[LoFirrtl.type_of_fexpr]in E1810. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 in E1810.
 have [T1789 E1789]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1789%num _ (ActualFlatEdgeView.view_nodes view 1789%num (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1810%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1789.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 in T1789. cbn in T1789.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1789.
 cbn[LoFirrtl.type_of_fexpr]in E1789. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 in E1789.
 have [T1788 E1788]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1788%num _ (ActualFlatEdgeView.view_nodes view 1788%num (@Eref VarOrder.T (1789%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1788.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1789 in T1788. cbn in T1788.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1788.
 cbn[LoFirrtl.type_of_fexpr]in E1788. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1789 in E1788.
 have [T979 E979]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 979%num _ (ActualFlatEdgeView.view_nodes view 979%num (@Eref VarOrder.T (1788%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T979.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1789 ?T1788 in T979. cbn in T979.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E979.
 cbn[LoFirrtl.type_of_fexpr]in E979. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1789 ?T1788 in E979.
 have E980:=reference view 980%num 979%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E7683:=reference view 7683%num 980%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T9043 E9043]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 9043%num _ (ActualFlatEdgeView.view_nodes view 9043%num (@Eref VarOrder.T (7683%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T9043.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1789 ?T1788 ?T979 in T9043. cbn in T9043.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E9043.
 cbn[LoFirrtl.type_of_fexpr]in E9043. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1789 ?T1788 ?T979 in E9043.
 have E9044:=reference view 9044%num 9043%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 rewrite ?E9044 ?E9043 ?E7683 ?E980 ?E979 ?E1788 ?E1789 ?E1810 ?E1822 ?E1826 ?E1827 ?E1828 ?E1829.
 rewrite Response Read Write.
 unfold address_format.
 cbn -[firrtl.LoCircuit.LoCircuit.fit zext extract is_zero].
 rewrite ?zext0 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite sign_prefix. reflexivity.
Qed.
Theorem active_load_address {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 1808%num(ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 13%num(ActualRegisterLane.lane_store view))=false ->
 Store.acc 9052%num(ActualRegisterLane.lane_store view)=address_format(Store.acc 9%num(ActualRegisterLane.lane_store view)).
Proof.
 move=> Response Read.
 have T9:TE.vtyp 9%num(ActualFlatEdgeView.view_types view)=Fuint 39 by typed.
 have T980:TE.vtyp 980%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7683:TE.vtyp 7683%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T9044:TE.vtyp 9044%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T988:TE.vtyp 988%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7687:TE.vtyp 7687%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T9052:TE.vtyp 9052%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have [T1832 E1832]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1832%num _ (ActualFlatEdgeView.view_nodes view 1832%num (@Eprim_unop VarOrder.T (Uextr 38 38) (@Eref VarOrder.T (9%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1832.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 in T1832. cbn in T1832.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1832.
 cbn[LoFirrtl.type_of_fexpr]in E1832. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 in E1832.
 have [T1831 E1831]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1831%num _ (ActualFlatEdgeView.view_nodes view 1831%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (1832%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1831.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 in T1831. cbn in T1831.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1831.
 cbn[LoFirrtl.type_of_fexpr]in E1831. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 in E1831.
 have [T1830 E1830]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1830%num _ (ActualFlatEdgeView.view_nodes view 1830%num (@Emux VarOrder.T (@Eref VarOrder.T (1831%num)) (@Econst VarOrder.T (Fuint 25) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 25) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1830.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 in T1830. cbn in T1830.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1830.
 cbn[LoFirrtl.type_of_fexpr]in E1830. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 in E1830.
 have [T1825 E1825]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1825%num _ (ActualFlatEdgeView.view_nodes view 1825%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (1830%num)) (@Eref VarOrder.T (9%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1825.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 in T1825. cbn in T1825.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1825.
 cbn[LoFirrtl.type_of_fexpr]in E1825. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 in E1825.
 have [T1816 E1816]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1816%num _ (ActualFlatEdgeView.view_nodes view 1816%num (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Eref VarOrder.T (1825%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1816.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 ?T1825 in T1816. cbn in T1816.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1816.
 cbn[LoFirrtl.type_of_fexpr]in E1816. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 ?T1825 in E1816.
 have [T1797 E1797]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1797%num _ (ActualFlatEdgeView.view_nodes view 1797%num (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1816%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1797.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 in T1797. cbn in T1797.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1797.
 cbn[LoFirrtl.type_of_fexpr]in E1797. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 in E1797.
 have [T1796 E1796]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1796%num _ (ActualFlatEdgeView.view_nodes view 1796%num (@Eref VarOrder.T (1797%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1796.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1797 in T1796. cbn in T1796.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1796.
 cbn[LoFirrtl.type_of_fexpr]in E1796. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1797 in E1796.
 have [T987 E987]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 987%num _ (ActualFlatEdgeView.view_nodes view 987%num (@Eref VarOrder.T (1796%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T987.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1797 ?T1796 in T987. cbn in T987.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E987.
 cbn[LoFirrtl.type_of_fexpr]in E987. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1797 ?T1796 in E987.
 have E988:=reference view 988%num 987%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E7687:=reference view 7687%num 988%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T9051 E9051]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 9051%num _ (ActualFlatEdgeView.view_nodes view 9051%num (@Eref VarOrder.T (7687%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T9051.
 rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1797 ?T1796 ?T987 in T9051. cbn in T9051.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E9051.
 cbn[LoFirrtl.type_of_fexpr]in E9051. rewrite ?T9 ?T980 ?T7683 ?T9044 ?T988 ?T7687 ?T9052 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1797 ?T1796 ?T987 in E9051.
 have E9052:=reference view 9052%num 9051%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 rewrite ?E9052 ?E9051 ?E7687 ?E988 ?E987 ?E1796 ?E1797 ?E1816 ?E1825 ?E1830 ?E1831 ?E1832.
 rewrite Response Read.
 unfold address_format.
 cbn -[firrtl.LoCircuit.LoCircuit.fit zext extract is_zero].
 rewrite ?zext0 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite sign_prefix. reflexivity.
Qed.
Print Assumptions active_store_address.
Print Assumptions active_load_address.
End MemoryDataAddressRoute.
