From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring.
Module XbarZeroValid.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition positions : seq nat := [::94893;94894;94895;94896;94952;94968;94962;95039;102740].
Definition statements : seq C.stmt := [::lo_module_0_stmt_94893;lo_module_0_stmt_94894;lo_module_0_stmt_94895;lo_module_0_stmt_94896;lo_module_0_stmt_94952;lo_module_0_stmt_94968;lo_module_0_stmt_94962;lo_module_0_stmt_95039;lo_module_0_stmt_102740].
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
Lemma type_7258:TE.vtyp 7258%num(ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 7258%num 2 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_7204:TE.vtyp 7204%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 7204%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_7210:TE.vtyp 7210%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 7210%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_7216:TE.vtyp 7216%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 7216%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_7222:TE.vtyp 7222%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 7222%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_7268:TE.vtyp 7268%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 7268%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_270:TE.vtyp 270%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 270%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma type_269:TE.vtyp 269%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 269%num 1 ltac:(vm_compute; reflexivity)). Qed.
Lemma alias_7258:Store.acc 7258%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7279%num(ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.lane_reference_connection view 7258%num 7279%num 2 ltac:(member)type_7258). Qed.
Lemma alias_7268:Store.acc 7268%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7285%num(ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.lane_reference_connection view 7268%num 7285%num 1 ltac:(member)type_7268). Qed.
Lemma alias_7222:Store.acc 7222%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 270%num(ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.lane_reference_connection view 7222%num 270%num 1 ltac:(member)type_7222). Qed.
Lemma alias_270:Store.acc 270%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 269%num(ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.lane_reference_connection view 270%num 269%num 1 ltac:(member)type_270). Qed.
Theorem chosen_zero_route :LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.lane_store view))=[::false;false] ->Store.acc 7268%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 269%num(ActualRegisterLane.lane_store view)).
Proof.
 move=> Fitted.
 have Stable:LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.lane_store view))=Store.acc 7258%num(ActualRegisterLane.lane_store view) by rewrite alias_7258 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have Chosen:Store.acc 7258%num(ActualRegisterLane.lane_store view)=[::false;false] by rewrite -Stable.
 have N7339:=ActualFlatEdgeView.view_nodes view 7339%num (@Evalidif VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 7258%num))(@Eref VarOrder.T 7222%num))ltac:(member).
 have T7339:=proj1 N7339. change(TE.vtyp 7339%num(ActualFlatEdgeView.view_types view)=TE.vtyp 7222%num(ActualFlatEdgeView.view_types view))in T7339. rewrite type_7222 in T7339.
 destruct N7339 as[_[word[Eval A7339]]].
 cbn[LoFormalExpr.LoFormalExpr.formal_value LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr]in Eval.
 rewrite type_7258 Chosen in Eval.
 change(Some(Store.acc 7222%num(ActualRegisterLane.lane_store view))=Some word)in Eval.
 have Equal:=Some_inj Eval. subst word.
 change(Store.acc 7339%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 7222%num(ActualFlatEdgeView.view_types view))(Store.acc 7222%num(ActualRegisterLane.lane_store view)))in A7339. rewrite type_7222 in A7339.
 have N7338:=ActualFlatEdgeView.view_nodes view 7338%num (@Emux VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 7258%num))(@Eref VarOrder.T 7216%num)(@Eref VarOrder.T 7339%num))ltac:(member).
 have T7338:=proj1 N7338. cbn[LoFirrtl.type_of_fexpr]in T7338. rewrite type_7216 T7339 in T7338.
 have [_ A7338]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7338 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7338. cbn[LoFirrtl.type_of_fexpr]in A7338. rewrite type_7216 T7339 in A7338.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7338. cbn[LoFirrtl.type_of_fexpr]in A7338. rewrite type_7258 Chosen in A7338.
 rewrite ?zext0 in A7338.
 change(Store.acc 7338%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7339%num(ActualRegisterLane.lane_store view)))in A7338.
 have N7337:=ActualFlatEdgeView.view_nodes view 7337%num (@Emux VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::false;true])(@Eref VarOrder.T 7258%num))(@Eref VarOrder.T 7210%num)(@Eref VarOrder.T 7338%num))ltac:(member).
 have T7337:=proj1 N7337. cbn[LoFirrtl.type_of_fexpr]in T7337. rewrite type_7210 T7338 in T7337.
 have [_ A7337]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7337 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7337. cbn[LoFirrtl.type_of_fexpr]in A7337. rewrite type_7210 T7338 in A7337.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7337. cbn[LoFirrtl.type_of_fexpr]in A7337. rewrite type_7258 Chosen in A7337.
 rewrite ?zext0 in A7337.
 change(Store.acc 7337%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7338%num(ActualRegisterLane.lane_store view)))in A7337.
 have N7295:=ActualFlatEdgeView.view_nodes view 7295%num (@Emux VarOrder.T(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::true;true])(@Eref VarOrder.T 7258%num))(@Eref VarOrder.T 7204%num)(@Eref VarOrder.T 7337%num))ltac:(member).
 have T7295:=proj1 N7295. cbn[LoFirrtl.type_of_fexpr]in T7295. rewrite type_7204 T7337 in T7295.
 have [_ A7295]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7295 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7295. cbn[LoFirrtl.type_of_fexpr]in A7295. rewrite type_7204 T7337 in A7295.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7295. cbn[LoFirrtl.type_of_fexpr]in A7295. rewrite type_7258 Chosen in A7295.
 rewrite ?zext0 in A7295.
 change(Store.acc 7295%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7337%num(ActualRegisterLane.lane_store view)))in A7295.
 have N7285:=ActualFlatEdgeView.view_nodes view 7285%num (@Eref VarOrder.T 7295%num)ltac:(member).
 have [_ A7285]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7285 Logic.eq_refl.
 change(Store.acc 7285%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 7295%num(ActualFlatEdgeView.view_types view))(Store.acc 7295%num(ActualRegisterLane.lane_store view)))in A7285. rewrite T7295 in A7285.
 by rewrite alias_7268 A7285 A7295 A7337 A7338 A7339 alias_7222 alias_270 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma bit_true b : is_zero [::b] = false -> b = true.
Proof. destruct b; vm_compute; intros H; [reflexivity|discriminate]. Qed.
Theorem selected : LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.lane_store view))=[::false;false] ->
 is_zero(Store.acc 7268%num(ActualRegisterLane.lane_store view))=false ->
 Store.acc 7222%num(ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Choice Live. have Route:=chosen_zero_route Choice.
 have Same:Store.acc 7222%num(ActualRegisterLane.lane_store view)=Store.acc 7268%num(ActualRegisterLane.lane_store view).
 { rewrite Route alias_7222 alias_270 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity. }
 have [b Word]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit (Store.acc 7285%num(ActualRegisterLane.lane_store view)).
 have Bus:=Logic.eq_trans alias_7268 Word.
 have Zero:=Logic.eq_trans (Logic.eq_sym (f_equal is_zero Bus)) Live.
 have Bit:=bit_true b Zero.
 exact (Logic.eq_trans Same (Logic.eq_trans Bus (f_equal (fun x=>[::x]) Bit))).
Qed.
End Actual.
Print Assumptions chosen_zero_route.
Print Assumptions selected.
End XbarZeroValid.
