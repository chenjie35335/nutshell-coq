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
(* Port of DUTMemoryRequestAddress. The LSU source
   path and idle selection are unchanged. Six local type equations
   suffice to check the unselected LSU input. *)
Module MemoryDataRequest.
Definition x0_pending_filter (st:LoCircuit.LoCircuit.stmt) := match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end.
Definition initial_check (kv:VarOrder.T * fgtyp) :=
 TE.vtyp kv.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2.
Definition positions := [::94102;22999;23514;94104;23515;18338;18339;18332;18484;18553;17991;93895;23193;18531;18217;18431;18439;18447;18455;18464;18474].
Definition statements := [::lo_module_0_stmt_94102;lo_module_0_stmt_22999;lo_module_0_stmt_23514;lo_module_0_stmt_94104;lo_module_0_stmt_23515;lo_module_0_stmt_18338;lo_module_0_stmt_18339;lo_module_0_stmt_18332;lo_module_0_stmt_18484;lo_module_0_stmt_18553;lo_module_0_stmt_17991;lo_module_0_stmt_93895;lo_module_0_stmt_23193;lo_module_0_stmt_18531;lo_module_0_stmt_18217;lo_module_0_stmt_18431;lo_module_0_stmt_18439;lo_module_0_stmt_18447;lo_module_0_stmt_18455;lo_module_0_stmt_18464;lo_module_0_stmt_18474].
Lemma rows : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n := size lo_module_0_stmts in all (fun i => i < n) positions.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(7574%num,Fuint 64);(7570%num,Fuint 64);(80153%num,Fuint 3);(8356%num,Fuint 64);(8354%num,Fuint 64);(76069%num,Fuint 64);(76068%num,Fuint 64);(80172%num,Fuint 64);(103%num,Fuint 39);(8573%num,Fuint 39);(76388%num,Fuint 39);(80195%num,Fuint 39)].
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
Ltac output_ref := apply reference; [cbn [statements List.In];tauto|cbn [typed_fields List.In];tauto].
Theorem request_103_source {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (103%num) (ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc (80469%num) (ActualRegisterLane.lane_store view)).
Proof.
 have E0 : Store.acc (103%num) (ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc (8573%num) (ActualRegisterLane.lane_store view)) by output_ref.
 have E1 : Store.acc (8573%num) (ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc (76388%num) (ActualRegisterLane.lane_store view)) by output_ref.
 have E2 : Store.acc (76388%num) (ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc (80195%num) (ActualRegisterLane.lane_store view)) by output_ref.
 have E3 : Store.acc (80195%num) (ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc (80469%num) (ActualRegisterLane.lane_store view)) by output_ref.
 by rewrite E0 E1 E2 E3 ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma unary_ref op source store te :
 firrtl.LoCircuit.LoCircuit.value(@Eprim_unop VarOrder.T op(@Eref VarOrder.T source))store te=
 LoFirrtl.eunop_op op(TE.vtyp source te)(Store.acc source store).
Proof. reflexivity. Qed.
Lemma extract_low64 word:extract 63 0 word=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. symmetry. exact(low_as_extract word(erefl true:0<64)). Qed.
Lemma extract_low39 word:extract 38 0 word=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)word.
Proof. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. symmetry. exact(low_as_extract word(erefl true:0<39)). Qed.
Lemma tail65 word:low(size(firrtl.LoCircuit.LoCircuit.fit(Fuint 65)word)-1)(firrtl.LoCircuit.LoCircuit.fit(Fuint 65)word)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. exact(low_low word (erefl true:64<=65)). Qed.
Lemma fit39_over64 word:firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)word.
Proof. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(low_low word(erefl true:39<=64)). Qed.
Theorem idle_request_address {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80153%num(ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 103%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7574%num(ActualRegisterLane.lane_store view)))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7570%num(ActualRegisterLane.lane_store view)))).
Proof. move=>Idle.
 have T7574:TE.vtyp 7574%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7570:TE.vtyp 7570%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T80141:TE.vtyp 80153%num(ActualFlatEdgeView.view_types view)=Fuint 3 by typed.
 have T8356:TE.vtyp 8356%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T8354:TE.vtyp 8354%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T76057:TE.vtyp 76069%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T76056:TE.vtyp 76068%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T80160:TE.vtyp 80172%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T80291 := proj1 (ActualFlatEdgeView.view_nodes view 80303%num (@Evalidif VarOrder.T (@Eref VarOrder.T (80307%num)) (@Eref VarOrder.T (76069%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18431 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80291. rewrite T76057 in T80291. cbn in T80291.
 have T80278 := proj1 (ActualFlatEdgeView.view_nodes view 80290%num (@Emux VarOrder.T (@Eref VarOrder.T (80295%num)) (@Eref VarOrder.T (76069%num)) (@Eref VarOrder.T (80303%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18439 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80278. rewrite T76057 T80291 in T80278. cbn in T80278.
 have T80265 := proj1 (ActualFlatEdgeView.view_nodes view 80277%num (@Emux VarOrder.T (@Eref VarOrder.T (80282%num)) (@Eref VarOrder.T (76069%num)) (@Eref VarOrder.T (80290%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18447 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80265. rewrite T76057 T80278 in T80265. cbn in T80265.
 have T80255 := proj1 (ActualFlatEdgeView.view_nodes view 80267%num (@Evalidif VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (80271%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) (@Eref VarOrder.T (80277%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18455 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80255. rewrite T80265 in T80255. cbn in T80255.
 have T80243 := proj1 (ActualFlatEdgeView.view_nodes view 80255%num (@Emux VarOrder.T (@Eref VarOrder.T (80258%num)) (@Eref VarOrder.T (76069%num)) (@Eref VarOrder.T (80267%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18464 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80243. rewrite T76057 T80255 in T80243. cbn in T80243.
 have T80228 := proj1 (ActualFlatEdgeView.view_nodes view 80240%num (@Evalidif VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (80125%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) (@Eref VarOrder.T (80255%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18474 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80228. rewrite T80243 in T80228. cbn in T80228.
 have E8356:=reference view 8356%num 7574%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T75901 E75901]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 75913%num _ (ActualFlatEdgeView.view_nodes view 75913%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (8356%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T75901.
 rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 in T75901. cbn in T75901.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E75901.
 cbn[LoFirrtl.type_of_fexpr]in E75901. rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 in E75901.
 have E76057:=reference view 76069%num 75913%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E8354:=reference view 8354%num 7570%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E76056:=reference view 76068%num 8354%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T80353 E80353]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 80365%num _ (ActualFlatEdgeView.view_nodes view 80365%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (76069%num)) (@Eref VarOrder.T (76068%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T80353.
 rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 in T80353. cbn in T80353.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E80353.
 cbn[LoFirrtl.type_of_fexpr]in E80353. rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 in E80353.
 have [T80229 E80229]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 80241%num _ (ActualFlatEdgeView.view_nodes view 80241%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (80365%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T80229.
 rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 in T80229. cbn in T80229.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E80229.
 cbn[LoFirrtl.type_of_fexpr]in E80229. rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 in E80229.
 have [T80114 E80114]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 80126%num _ (ActualFlatEdgeView.view_nodes view 80126%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (80153%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T80114.
 rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 ?T80229 in T80114. cbn in T80114.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E80114.
 cbn[LoFirrtl.type_of_fexpr]in E80114. rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 ?T80229 in E80114.
 rewrite Idle in E80114. change(Store.acc 80126%num(ActualRegisterLane.lane_store view)=[::true])in E80114.
 have [T80159 E80159]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 80171%num _ (ActualFlatEdgeView.view_nodes view 80171%num (@Emux VarOrder.T (@Eref VarOrder.T (80126%num)) (@Eref VarOrder.T (80241%num)) (@Eref VarOrder.T (80240%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T80159.
 rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 ?T80229 ?T80114 in T80159. cbn in T80159.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E80159.
 cbn[LoFirrtl.type_of_fexpr]in E80159. rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 ?T80229 ?T80114 in E80159.
 have E80160:=reference view 80172%num 80171%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T80457 E80457]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 80469%num _ (ActualFlatEdgeView.view_nodes view 80469%num (@Eprim_unop VarOrder.T (Uextr 38 0) (@Eref VarOrder.T (80172%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T80457.
 rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 ?T80229 ?T80114 ?T80159 in T80457. cbn in T80457.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E80457.
 cbn[LoFirrtl.type_of_fexpr]in E80457. rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 ?T80229 ?T80114 ?T80159 in E80457.
 rewrite(request_103_source view).
 rewrite ?E80457 ?E80160 ?E80159 ?E80114 ?E80229 ?E80353 ?E76056 ?E8354 ?E76057 ?E75901 ?E8356.
 cbn -[firrtl.LoCircuit.LoCircuit.fit zext low extract LoFirrtl.addB_ext].
 rewrite ?zext0 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ?extract_low64 ?extract_low39 ?tail65 ?fit39_over64 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
Print Assumptions idle_request_address.
End MemoryDataRequest.
