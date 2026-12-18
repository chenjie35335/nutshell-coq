From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring.
Module XbarCPUResponseReady.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition positions : seq nat := [::94982;94983;94984;94985;95012;102857;95035;102746;99289;102832].
Definition statements : seq C.stmt := [::lo_module_0_stmt_94982;lo_module_0_stmt_94983;lo_module_0_stmt_94984;lo_module_0_stmt_94985;lo_module_0_stmt_95012;lo_module_0_stmt_102857;lo_module_0_stmt_95035;lo_module_0_stmt_102746;lo_module_0_stmt_99289;lo_module_0_stmt_102832].
Definition pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in C.reg_ids lo_module_0_stmts)
 | _ => true end.
Lemma selected_statements : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute; reflexivity. Qed.
Lemma checked : all pending_filter statements.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env.
Lemma member st : List.In st statements -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> InList. unfold C.pending. apply List.filter_In. split.
 - have Present := InList. rewrite -selected_statements in Present.
   apply (selected_nth_member (@Sskip VarOrder.T) _ positions); last exact Present.
   move=> i I. exact (N.all_list_member _ _ _ _ bounds I).
 - exact (N.all_list_member _ _ _ _ checked InList).
Qed.
Ltac member := apply member; unfold statements; repeat (first [left; reflexivity|right]).
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type_7196:TE.vtyp 7196%num(ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 7196%num 2 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_46:TE.vtyp 46%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 46%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_45:TE.vtyp 45%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 45%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_258:TE.vtyp 258%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 258%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_257:TE.vtyp 257%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 257%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_94:TE.vtyp 94%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 94%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_216:TE.vtyp 216%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 216%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_230:TE.vtyp 230%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 230%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_244:TE.vtyp 244%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 244%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma alias_46:Store.acc 46%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 45%num(ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.lane_reference_connection view 46%num 45%num 1 ltac:(member) type_46). Qed.
Lemma alias_45:Store.acc 45%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7227%num(ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.lane_reference_connection view 45%num 7227%num 1 ltac:(member) type_45). Qed.
Lemma alias_258:Store.acc 258%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 257%num(ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.lane_reference_connection view 258%num 257%num 1 ltac:(member) type_258). Qed.
Lemma alias_257:Store.acc 257%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 94%num(ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.lane_reference_connection view 257%num 94%num 1 ltac:(member) type_257). Qed.
Lemma alias_94:Store.acc 94%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 93%num(ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.lane_reference_connection view 94%num 93%num 1 ltac:(member) type_94). Qed.
Theorem ready : Store.acc 7196%num(ActualRegisterLane.lane_store view)=[::false;false] ->
 Store.acc 93%num(ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 46%num(ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Chosen Ready.
 have N7271:=ActualFlatEdgeView.view_nodes view 7271%num (@Evalidif VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 7196%num))(@Eref VarOrder.T 258%num))ltac:(member).
 have T7271:=proj1 N7271. change(TE.vtyp 7271%num(ActualFlatEdgeView.view_types view)=TE.vtyp 258%num(ActualFlatEdgeView.view_types view))in T7271. rewrite type_258 in T7271.
 destruct N7271 as[_[word[Eval A7271]]].
 cbn[LoFormalExpr.LoFormalExpr.formal_value LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr]in Eval.
 rewrite type_7196 Chosen in Eval.
 change(Some(Store.acc 258%num(ActualRegisterLane.lane_store view))=Some word)in Eval.
 have Equal:=Some_inj Eval. subst word.
 change(Store.acc 7271%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 258%num(ActualFlatEdgeView.view_types view))(Store.acc 258%num(ActualRegisterLane.lane_store view)))in A7271. rewrite type_258 in A7271.
 have N7270:=ActualFlatEdgeView.view_nodes view 7270%num (@Emux VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 7196%num))(@Eref VarOrder.T 244%num)(@Eref VarOrder.T 7271%num))ltac:(member).
 have T7270:=proj1 N7270. cbn[LoFirrtl.type_of_fexpr]in T7270. rewrite type_244 T7271 in T7270.
 have [_ A7270]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7270 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7270. cbn[LoFirrtl.type_of_fexpr]in A7270. rewrite type_244 T7271 in A7270.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7270. cbn[LoFirrtl.type_of_fexpr]in A7270. rewrite type_7196 Chosen in A7270.
 rewrite ?zext0 in A7270.
 change(Store.acc 7270%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7271%num(ActualRegisterLane.lane_store view)))in A7270.
 have N7269:=ActualFlatEdgeView.view_nodes view 7269%num (@Emux VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::false;true])(@Eref VarOrder.T 7196%num))(@Eref VarOrder.T 230%num)(@Eref VarOrder.T 7270%num))ltac:(member).
 have T7269:=proj1 N7269. cbn[LoFirrtl.type_of_fexpr]in T7269. rewrite type_230 T7270 in T7269.
 have [_ A7269]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7269 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7269. cbn[LoFirrtl.type_of_fexpr]in A7269. rewrite type_230 T7270 in A7269.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7269. cbn[LoFirrtl.type_of_fexpr]in A7269. rewrite type_7196 Chosen in A7269.
 rewrite ?zext0 in A7269.
 change(Store.acc 7269%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7270%num(ActualRegisterLane.lane_store view)))in A7269.
 have N7242:=ActualFlatEdgeView.view_nodes view 7242%num (@Emux VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::true;true])(@Eref VarOrder.T 7196%num))(@Eref VarOrder.T 216%num)(@Eref VarOrder.T 7269%num))ltac:(member).
 have T7242:=proj1 N7242. cbn[LoFirrtl.type_of_fexpr]in T7242. rewrite type_216 T7269 in T7242.
 have [_ A7242]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7242 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7242. cbn[LoFirrtl.type_of_fexpr]in A7242. rewrite type_216 T7269 in A7242.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7242. cbn[LoFirrtl.type_of_fexpr]in A7242. rewrite type_7196 Chosen in A7242.
 rewrite ?zext0 in A7242.
 change(Store.acc 7242%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7269%num(ActualRegisterLane.lane_store view)))in A7242.
 have N7227:=ActualFlatEdgeView.view_nodes view 7227%num (@Eref VarOrder.T 7242%num)ltac:(member).
 have [_ A7227]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7227 Logic.eq_refl.
 change(Store.acc 7227%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 7242%num(ActualFlatEdgeView.view_types view))(Store.acc 7242%num(ActualRegisterLane.lane_store view)))in A7227. rewrite T7242 in A7227.
 by rewrite alias_46 alias_45 A7227 A7242 A7269 A7270 A7271 alias_258 alias_257 alias_94 Ready.
Qed.
End Actual.
Print Assumptions ready.
End XbarCPUResponseReady.
