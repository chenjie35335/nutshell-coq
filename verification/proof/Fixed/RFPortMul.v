From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets TypeFlowCertificates LoExpressionFacts LoRFInitializationFacts MUL64Arithmetic.
From NutFixed Require Import DUTAdd64Cone RFPortBitwise.
From NutFixed Require Import RFPortMulPipeline.
Module RFMultiply.
Definition is_node (st:firrtl.LoCircuit.LoCircuit.stmt) := match st with Snode _ _=>true | _=>false end.
Lemma extract_low hi lo width word : hi+1<=width -> extract hi lo(low width word)=extract hi lo word.
Proof. intro Bound. by rewrite /extract (low_low _ Bound). Qed.
End RFMultiply.
Module DUTMULProductBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18605;lo_module_0_stmt_18607;lo_module_0_stmt_18608].
Definition positions : seq nat := [::18605;18607;18608].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.

Lemma source_nodes : all RFMultiply.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End DUTMULProductBindings.
Module DUTMULProductTypes.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(80115%num,Fuint 65);(80114%num,Fuint 65)].
Lemma initial_types : all DUTALUBitwise64WireTypes.wire_initial_check typed_fields=true.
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
 cbn [DUTALUBitwise64WireTypes.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
End DUTMULProductTypes.
Module DUTMULProduct.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size DUTMULProductBindings.statements ->nth (@Sskip VarOrder.T) DUTMULProductBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply DUTMULProductBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) DUTMULProductBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTMULProductBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)DUTMULProductBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Theorem actual_product {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 64(Store.acc 80113%num(ActualRegisterLane.lane_store view))=NutProof.MUL64Arithmetic.MUL64Arithmetic.calculate(Store.acc 80122%num(ActualRegisterLane.lane_store view))(Store.acc 80121%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_18605 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_18607 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_18608 Logic.eq_refl Logic.eq_refl.
 have LT:=DUTMULProductTypes.field_type view 80115%num(Fuint 65)(or_introl Logic.eq_refl).
 have RT:=DUTMULProductTypes.field_type view 80114%num(Fuint 65)(or_intror(or_introl Logic.eq_refl)).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0,T1,V1. rewrite LT in T0,V0. rewrite RT in T1,V1.
 change(Store.acc 80122%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 80115%num(ActualRegisterLane.lane_store view)))in V0.
 change(Store.acc 80121%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 80114%num(ActualRegisterLane.lane_store view)))in V1.
 have LS:size(Store.acc 80122%num(ActualRegisterLane.lane_store view))=65 by rewrite V0 NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_size.
 have RS:size(Store.acc 80121%num(ActualRegisterLane.lane_store view))=65 by rewrite V1 NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_size.
 have[TP VP]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in VP. cbn[LoFirrtl.type_of_fexpr]in VP. rewrite T0 T1 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VP.
 change(Store.acc 80113%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 130)(LoFirrtl.Sfull_mul(Store.acc 80122%num(ActualRegisterLane.lane_store view))(Store.acc 80121%num(ActualRegisterLane.lane_store view))))in VP.
 have PS:size(LoFirrtl.Sfull_mul(Store.acc 80122%num(ActualRegisterLane.lane_store view))(Store.acc 80121%num(ActualRegisterLane.lane_store view))) = 130 by rewrite LoFirrtl.size_Sfull_mul LS RS.
 rewrite VP(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS). exact(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_product_low64 _ _ LS RS).
Qed.
End DUTMULProduct.
Module DUTMULProductInputs.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_casts {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80122%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 80115%num(ActualRegisterLane.lane_store view)) /\
 Store.acc 80121%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 80114%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=DUTMULProduct.equation view 0 lo_module_0_stmt_18605 Logic.eq_refl Logic.eq_refl.
 have E1:=DUTMULProduct.equation view 1 lo_module_0_stmt_18607 Logic.eq_refl Logic.eq_refl.
 have E2:=DUTMULProduct.equation view 2 lo_module_0_stmt_18608 Logic.eq_refl Logic.eq_refl.
 have LT:=DUTMULProductTypes.field_type view 80115%num(Fuint 65)(or_introl Logic.eq_refl).
 have RT:=DUTMULProductTypes.field_type view 80114%num(Fuint 65)(or_intror(or_introl Logic.eq_refl)).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0,T1,V1. rewrite LT in T0,V0. rewrite RT in T1,V1.
 change(Store.acc 80122%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 80115%num(ActualRegisterLane.lane_store view)))in V0.
 change(Store.acc 80121%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 80114%num(ActualRegisterLane.lane_store view)))in V1.
 exact(conj V0 V1).
Qed.
Theorem actual_product_width {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 80113%num(ActualRegisterLane.lane_store view)) = 130.
Proof.
 have E0:=DUTMULProduct.equation view 0 lo_module_0_stmt_18605 Logic.eq_refl Logic.eq_refl.
 have E1:=DUTMULProduct.equation view 1 lo_module_0_stmt_18607 Logic.eq_refl Logic.eq_refl.
 have E2:=DUTMULProduct.equation view 2 lo_module_0_stmt_18608 Logic.eq_refl Logic.eq_refl.
 have LT:=DUTMULProductTypes.field_type view 80115%num(Fuint 65)(or_introl Logic.eq_refl).
 have RT:=DUTMULProductTypes.field_type view 80114%num(Fuint 65)(or_intror(or_introl Logic.eq_refl)).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0,T1,V1. rewrite LT in T0,V0. rewrite RT in T1,V1.
 change(Store.acc 80122%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 80115%num(ActualRegisterLane.lane_store view)))in V0.
 change(Store.acc 80121%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 80114%num(ActualRegisterLane.lane_store view)))in V1.
 have LS:size(Store.acc 80122%num(ActualRegisterLane.lane_store view))=65 by rewrite V0 NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_size.
 have RS:size(Store.acc 80121%num(ActualRegisterLane.lane_store view))=65 by rewrite V1 NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_size.
 have[TP VP]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in VP. cbn[LoFirrtl.type_of_fexpr]in VP. rewrite T0 T1 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VP.
 change(Store.acc 80113%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 130)(LoFirrtl.Sfull_mul(Store.acc 80122%num(ActualRegisterLane.lane_store view))(Store.acc 80121%num(ActualRegisterLane.lane_store view))))in VP.
 by rewrite VP NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_size.
Qed.
Theorem actual_product_from_inputs {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 80115%num(ActualRegisterLane.lane_store view))=65 ->
 size(Store.acc 80114%num(ActualRegisterLane.lane_store view))=65 ->
 low 64(Store.acc 80113%num(ActualRegisterLane.lane_store view))=NutProof.MUL64Arithmetic.MUL64Arithmetic.calculate(Store.acc 80115%num(ActualRegisterLane.lane_store view))(Store.acc 80114%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>LS RS. have[C0 C1]:=actual_casts view.
 rewrite(DUTMULProduct.actual_product view)C0 C1(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RS). reflexivity.
Qed.
End DUTMULProductInputs.
Module DUTMULFullProduct.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size DUTMULProductBindings.statements ->nth (@Sskip VarOrder.T) DUTMULProductBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply DUTMULProductBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) DUTMULProductBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTMULProductBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)DUTMULProductBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Theorem actual_product {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80113%num(ActualRegisterLane.lane_store view)=LoFirrtl.Sfull_mul(Store.acc 80122%num(ActualRegisterLane.lane_store view))(Store.acc 80121%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_18605 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_18607 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_18608 Logic.eq_refl Logic.eq_refl.
 have LT:=DUTMULProductTypes.field_type view 80115%num(Fuint 65)(or_introl Logic.eq_refl).
 have RT:=DUTMULProductTypes.field_type view 80114%num(Fuint 65)(or_intror(or_introl Logic.eq_refl)).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0,T1,V1. rewrite LT in T0,V0. rewrite RT in T1,V1.
 change(Store.acc 80122%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 80115%num(ActualRegisterLane.lane_store view)))in V0.
 change(Store.acc 80121%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 80114%num(ActualRegisterLane.lane_store view)))in V1.
 have LS:size(Store.acc 80122%num(ActualRegisterLane.lane_store view))=65 by rewrite V0 NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_size.
 have RS:size(Store.acc 80121%num(ActualRegisterLane.lane_store view))=65 by rewrite V1 NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_size.
 have[TP VP]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in VP. cbn[LoFirrtl.type_of_fexpr]in VP. rewrite T0 T1 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VP.
 change(Store.acc 80113%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 130)(LoFirrtl.Sfull_mul(Store.acc 80122%num(ActualRegisterLane.lane_store view))(Store.acc 80121%num(ActualRegisterLane.lane_store view))))in VP.
 have PS:size(LoFirrtl.Sfull_mul(Store.acc 80122%num(ActualRegisterLane.lane_store view))(Store.acc 80121%num(ActualRegisterLane.lane_store view))) = 130 by rewrite LoFirrtl.size_Sfull_mul LS RS.
 rewrite VP(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS). reflexivity.
Qed.
End DUTMULFullProduct.
Module DUTMULResultBindings.

Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19049;lo_module_0_stmt_19054;lo_module_0_stmt_19111;lo_module_0_stmt_19112;lo_module_0_stmt_19113;lo_module_0_stmt_19114;lo_module_0_stmt_19115;lo_module_0_stmt_19117;lo_module_0_stmt_19118;lo_module_0_stmt_19119;lo_module_0_stmt_19120;lo_module_0_stmt_19121;lo_module_0_stmt_19124;lo_module_0_stmt_19125;lo_module_0_stmt_19126;lo_module_0_stmt_18612;lo_module_0_stmt_18626;lo_module_0_stmt_19146].
Definition positions : seq nat := [::19049;19054;19111;19112;19113;19114;19115;19117;19118;19119;19120;19121;19124;19125;19126;18612;18626;19146].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Definition wires : seq(VarOrder.T*fgtyp):=[::(76045%num,Fuint 7);(76391%num,Fuint 64);(79656%num,Fuint 130);(80111%num,Fsint 130)].

Definition type_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19049;lo_module_0_stmt_19054;lo_module_0_stmt_19111;lo_module_0_stmt_19112;lo_module_0_stmt_19113;lo_module_0_stmt_19114;lo_module_0_stmt_19115;lo_module_0_stmt_19117;lo_module_0_stmt_19118;lo_module_0_stmt_19119;lo_module_0_stmt_19120;lo_module_0_stmt_19121;lo_module_0_stmt_19124;lo_module_0_stmt_19125;lo_module_0_stmt_19126;lo_module_0_stmt_18612].
Definition type_frontier := wires.
Definition targets64:seq VarOrder.T:=[::79654%num;79653%num;79647%num;79650%num;79649%num;79648%num;79640%num;79641%num;79621%num].
Lemma certificate64:check_type_targets targets64(Fuint 64)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets1:seq VarOrder.T:=[::79597%num;79642%num;79655%num].
Lemma certificate1:check_type_targets targets1(Fuint 1)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets7:seq VarOrder.T:=[::76045%num].
Lemma certificate7:check_type_targets targets7(Fuint 7)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End DUTMULResultBindings.
Module DUTMULResultTypes.
Definition typed_fields : seq(VarOrder.T*fgtyp):=[::(76045%num,Fuint 7);(76391%num,Fuint 64);(79656%num,Fuint 130);(80111%num,Fsint 130)].
Lemma initial_types : all DUTALUBitwise64WireTypes.wire_initial_check typed_fields=true.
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
 cbn [DUTALUBitwise64WireTypes.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
End DUTMULResultTypes.
Module DUTMULResultFacts.







Inductive operation := MulOp.
Definition tag(op:operation):nat:=0.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19049;lo_module_0_stmt_19054;lo_module_0_stmt_19111;lo_module_0_stmt_19112].
Definition frontier op:=[::(76045%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(79597%num,false);(79642%num,false);(79655%num,true)].
Lemma type_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) DUTMULResultBindings.type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included : List.Forall (fun st=>List.In st DUTMULResultBindings.statements) DUTMULResultBindings.type_nodes.
Proof. unfold DUTMULResultBindings.type_nodes. repeat (apply List.Forall_cons;[cbn [DUTMULResultBindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) control_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_included : List.Forall (fun st=>List.In st DUTMULResultBindings.statements) control_nodes.
Proof. unfold control_nodes. repeat (apply List.Forall_cons;[cbn [DUTMULResultBindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_certificate op : all (fun field=>NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1 (Fuint 1) [::field.2]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) control_nodes)) (control_fields op)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque FixedNutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) DUTMULResultBindings.wires ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 exact (DUTMULResultTypes.field_type view identifier typ Member).
Qed.
Lemma actual_nodes {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) nodes :
 all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true ->
 List.Forall (fun st=>List.In st DUTMULResultBindings.statements) nodes ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)) nodes.
Proof.
 move=> Tags Included. apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
 have InB:=(proj1 (List.Forall_forall _ _) Included) st Member.
 have Pending:=DUTMULResultBindings.pending st InB. destruct st; try discriminate Tag.
 exact (ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type_facts {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.view_types view) DUTMULResultBindings.type_frontier /\
 List.Forall (type_node_equation (ActualFlatEdgeView.view_types view)) DUTMULResultBindings.type_nodes.
Proof.
 split.
 - apply List.Forall_forall. move=> [id typ] Member. exact (wire_type view id typ Member).
 - apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
   exact (actual_nodes view DUTMULResultBindings.type_nodes type_tags type_included).
Qed.
Lemma type64 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTMULResultBindings.targets64 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTMULResultBindings.type_frontier DUTMULResultBindings.type_nodes DUTMULResultBindings.targets64 (Fuint 64) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTMULResultBindings.certificate64 identifier Member).
Qed.
Lemma type1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTMULResultBindings.targets1 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTMULResultBindings.type_frontier DUTMULResultBindings.type_nodes DUTMULResultBindings.targets1 (Fuint 1) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTMULResultBindings.certificate1 identifier Member).
Qed.
Lemma type7 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTMULResultBindings.targets7 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 7.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTMULResultBindings.type_frontier DUTMULResultBindings.type_nodes DUTMULResultBindings.targets7 (Fuint 7) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTMULResultBindings.certificate7 identifier Member).
Qed.
Theorem control_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) op identifier bit :
 Store.acc (76045%num)(ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
 List.In (identifier,bit) (control_fields op) -> Store.acc identifier (ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Selected Member.
 have Frontiers:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier op).
 { constructor; last constructor. split; last exact Selected.
   apply (type7 view). cbn [DUTMULResultBindings.targets7 List.In];tauto. }
 have Equations:=actual_nodes view control_nodes control_tags control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (control_certificate op) Member.
 exact (proj2 (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) Frontiers Equations Check)).
Qed.
End DUTMULResultFacts.
Module DUTMULResult.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTMULResultBindings.pending;cbn[DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.type64;cbn[DUTMULResultBindings.targets64 List.In];tauto.
Lemma mux64 {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)sink control left right bit:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T control)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))DUTMULResultBindings.statements ->
 TE.vtyp left(ActualFlatEdgeView.view_types view)=Fuint 64 ->TE.vtyp right(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 Store.acc control(ActualRegisterLane.lane_store view)=[::bit] ->
 Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if bit then Store.acc left(ActualRegisterLane.lane_store view)else Store.acc right(ActualRegisterLane.lane_store view)).
Proof.
 move=>Member LT RT Control.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _(ActualFlatEdgeView.view_nodes view _ _(DUTMULResultBindings.pending _ Member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT maxnn NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Control Nat.max_id subnn zext0 in Value.
 destruct bit;cbn -[LoCircuit.LoCircuit.fit zext]in Value;rewrite ?zext0 in Value;exact Value.
Qed.
Theorem actual_result {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76045%num(ActualRegisterLane.lane_store view)=from_nat 7 0 ->
 Store.acc 76391%num(ActualRegisterLane.lane_store view)=low 64(Store.acc 79656%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have CD:=DUTMULResultFacts.control_value view DUTMULResultFacts.MulOp 79597%num false Function ltac:(cbn[DUTMULResultFacts.control_fields List.In];tauto).
 have CW:=DUTMULResultFacts.control_value view DUTMULResultFacts.MulOp 79642%num false Function ltac:(cbn[DUTMULResultFacts.control_fields List.In];tauto).
 have CM:=DUTMULResultFacts.control_value view DUTMULResultFacts.MulOp 79655%num true Function ltac:(cbn[DUTMULResultFacts.control_fields List.In];tauto).
 have EW:=mux64 view 79621%num 79642%num 79641%num 79640%num false ltac:(cbn[DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CW.
 have ED:=mux64 view 79640%num 79597%num 79648%num 79647%num false ltac:(cbn[DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CD.
 have EM:=mux64 view 79647%num 79655%num 79654%num 79653%num true ltac:(cbn[DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CM.
 have[_ Low]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 79654%num _(ActualFlatEdgeView.view_nodes view 79654%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 79656%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 79654%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 79656%num(ActualRegisterLane.lane_store view))))in Low.
 have OT:=DUTMULResultTypes.field_type view 76391%num(Fuint 64)(or_intror(or_introl Logic.eq_refl)).
 have Out:=ActualRegisterLane.lane_reference_connection view 76391%num 79621%num 64 ltac:(member)OT.
 rewrite Out EW ED EM Low !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite -(@low_as_extract 64 _ Logic.eq_refl) !low_low;reflexivity.
Qed.
Theorem actual_mul_output {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 64(Store.acc 79656%num(ActualRegisterLane.lane_store view))=low 64(Store.acc 80111%num(ActualRegisterLane.lane_store view)).
Proof.
 have RT:=DUTMULResultTypes.field_type view 80111%num(Fsint 130)(or_intror(or_intror(or_intror(or_introl Logic.eq_refl)))).
 have[_ Cast]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 80116%num _(ActualFlatEdgeView.view_nodes view 80116%num(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 80111%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Cast. rewrite RT in Cast.
 change(Store.acc 80116%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 130)(Store.acc 80111%num(ActualRegisterLane.lane_store view)))in Cast.
 have OT:=DUTMULResultTypes.field_type view 79656%num(Fuint 130)(or_intror(or_intror(or_introl Logic.eq_refl))).
 have Out:=ActualRegisterLane.lane_reference_connection view 79656%num 80116%num 130 ltac:(member)OT.
 rewrite Out Cast !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;reflexivity.
Qed.
End DUTMULResult.
Module DUTMULHighResultFacts.

Inductive operation:=SignedSigned|SignedUnsigned|UnsignedUnsigned.
Definition tag op:=match op with SignedSigned=>1|SignedUnsigned=>2|UnsignedUnsigned=>3 end.
Definition frontier op:=[::(76045%num,(Fuint 7,from_nat 7(tag op)))].
Definition fields:seq(VarOrder.T*bool):=[::(79597%num,false);(79642%num,false);(79655%num,false)].
Lemma certificate op:all(fun field=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1(Fuint 1)[::field.2]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) DUTMULResultFacts.control_nodes))fields=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque FixedNutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Theorem control_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states)op identifier bit:
 Store.acc 76045%num(ActualRegisterLane.lane_store view)=from_nat 7(tag op) ->
 List.In(identifier,bit)fields -> Store.acc identifier(ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=>Function Member.
 have Frontiers:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier op).
 { constructor;last constructor. split;last exact Function.
   apply(DUTMULResultFacts.type7 view). cbn[DUTMULResultBindings.targets7 List.In];tauto. }
 have Equations:=DUTMULResultFacts.actual_nodes view DUTMULResultFacts.control_nodes DUTMULResultFacts.control_tags DUTMULResultFacts.control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate op) Member.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)Frontiers Equations Check)).
Qed.
End DUTMULHighResultFacts.
Module DUTMULHighResult.






Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTMULResultBindings.pending;cbn[DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.type64;cbn[DUTMULResultBindings.targets64 List.In];tauto.
Theorem actual_result {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 Store.acc 76045%num(ActualRegisterLane.lane_store view)=from_nat 7(DUTMULHighResultFacts.tag op) ->
 Store.acc 76391%num(ActualRegisterLane.lane_store view)=extract 127 64(Store.acc 79656%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have CD:=DUTMULHighResultFacts.control_value view op 79597%num false Function ltac:(cbn[DUTMULHighResultFacts.fields List.In];tauto).
 have CW:=DUTMULHighResultFacts.control_value view op 79642%num false Function ltac:(cbn[DUTMULHighResultFacts.fields List.In];tauto).
 have CM:=DUTMULHighResultFacts.control_value view op 79655%num false Function ltac:(cbn[DUTMULHighResultFacts.fields List.In];tauto).
 have EW:=DUTMULResult.mux64 view 79621%num 79642%num 79641%num 79640%num false ltac:(cbn[DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CW.
 have ED:=DUTMULResult.mux64 view 79640%num 79597%num 79648%num 79647%num false ltac:(cbn[DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CD.
 have EM:=DUTMULResult.mux64 view 79647%num 79655%num 79654%num 79653%num false ltac:(cbn[DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CM.
 have[_ Low]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 79653%num _(ActualFlatEdgeView.view_nodes view 79653%num(@Eprim_unop VarOrder.T(Uextr 127 64)(@Eref VarOrder.T 79656%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 79653%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 79656%num(ActualRegisterLane.lane_store view))))in Low.
 have OT:=DUTMULResultTypes.field_type view 76391%num(Fuint 64)(or_intror(or_introl Logic.eq_refl)).
 have Out:=ActualRegisterLane.lane_reference_connection view 76391%num 79621%num 64 ltac:(member)OT.
 rewrite Out EW ED EM Low !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite !(low_low _ (leqnn 64)).
 have EWSize:size(extract 127 64(Store.acc 79656%num(ActualRegisterLane.lane_store view)))=64 by rewrite size_extract.
 rewrite -{1}EWSize. exact(low_size _).
Qed.
End DUTMULHighResult.
Module DUTMULFullPipelineArithmetic.





Ltac member:=apply DUTMULResultBindings.pending;cbn[DUTMULResultBindings.statements List.In];tauto.
Theorem actual_mul_output {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79656%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 130)(Store.acc 80111%num(ActualRegisterLane.lane_store view)).
Proof.
 have RT:=DUTMULResultTypes.field_type view 80111%num(Fsint 130)ltac:(cbn[DUTMULResultTypes.typed_fields List.In];tauto).
 have[_ Cast]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 80116%num _(ActualFlatEdgeView.view_nodes view 80116%num(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 80111%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Cast. rewrite RT in Cast.
 change(Store.acc 80116%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 130)(Store.acc 80111%num(ActualRegisterLane.lane_store view)))in Cast.
 have OT:=DUTMULResultTypes.field_type view 79656%num(Fuint 130)ltac:(cbn[DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=ActualRegisterLane.lane_reference_connection view 79656%num 80116%num 130 ltac:(member)OT.
 by rewrite Out Cast NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Section Views.
Context choices p0 p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)
 (v3:ActualFlatEdgeView.edge_view choices p3 s2 i3 s3)
 (v4:ActualFlatEdgeView.edge_view choices p4 s3 i4 s4).
Theorem four_edge_high_data:
 extract 127 64(Store.acc 79656%num(ActualRegisterLane.lane_store v4))=
 extract 127 64(LoFirrtl.Sfull_mul
 (LoCircuit.LoCircuit.fit(Fsint 65)(LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79615%num(ActualRegisterLane.lane_store v0))))
 (LoCircuit.LoCircuit.fit(Fsint 65)(LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79613%num(ActualRegisterLane.lane_store v0))))).
Proof.
 have[_[Left[Right Output]]]:=MDUMultiplierPipelineAlignment.four_edge_alignment choices p0 p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 v0 v1 v2 v3 v4.
 have Width:=DUTMULProductInputs.actual_product_width v1.
 rewrite !(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ Width)in Output.
 have Product:=DUTMULFullProduct.actual_product v1.
 have[CastLeft CastRight]:=DUTMULProductInputs.actual_casts v1.
 rewrite(actual_mul_output v4)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 (RFMultiply.extract_low 127 64 130 _ Logic.eq_refl)
 Output Product CastLeft CastRight Left Right. reflexivity.
Qed.
Theorem four_edge_high_result op:
 Store.acc 76045%num(ActualRegisterLane.lane_store v4)=from_nat 7(DUTMULHighResultFacts.tag op) ->
 Store.acc 76391%num(ActualRegisterLane.lane_store v4)=
 extract 127 64(LoFirrtl.Sfull_mul
 (LoCircuit.LoCircuit.fit(Fsint 65)(LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79615%num(ActualRegisterLane.lane_store v0))))
 (LoCircuit.LoCircuit.fit(Fsint 65)(LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79613%num(ActualRegisterLane.lane_store v0))))).
Proof.
 move=>Function. rewrite(DUTMULHighResult.actual_result v4 op Function).
 exact four_edge_high_data.
Qed.
End Views.
End DUTMULFullPipelineArithmetic.
Print Assumptions DUTMULFullPipelineArithmetic.four_edge_high_result.
Print Assumptions DUTMULResult.actual_result.
