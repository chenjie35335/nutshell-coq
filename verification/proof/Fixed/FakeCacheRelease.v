From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring.
Module FakeCacheRelease.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition positions : seq nat := [::99469;99470;99471].
Definition statements : seq C.stmt := [::lo_module_0_stmt_99469;lo_module_0_stmt_99470;lo_module_0_stmt_99471].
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
Definition fields : seq (VarOrder.T*nat) := [::(46%num,1);(211%num,1);(3432%num,1);(3430%num,1)].
Lemma wires : all(fun p=>check_wire S.table S.base p.1 p.2) fields.
Proof. vm_compute; reflexivity. Qed.
Lemma or_one word : C.fit(Fuint 1)(LoFirrtl.ebinop_op Bor (Fuint 1)(Fuint 1)[::true] word)=[::true].
Proof.
 cbn [LoFirrtl.ebinop_op]. rewrite !zext0.
 destruct word as [|b tail]; first reflexivity.
 rewrite /orB /lift0 lift_cons.
 unfold C.fit,zext. simpl. rewrite ?take0. reflexivity.
Qed.
Lemma typed {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) id :
 List.In (id,1) fields -> TE.vtyp id (view_types view)=Fuint 1.
Proof. move=> M. exact(wire(ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)id 1 (N.all_list_member _ _ _ _ wires M)). Qed.
Lemma or_step {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) sink lhs rhs :
 List.In (@Snode VarOrder.T sink (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs))) statements ->
 TE.vtyp lhs(view_types view)=Fuint 1 -> TE.vtyp rhs(view_types view)=Fuint 1 ->
 Store.acc lhs(lane_store view)=[::true] ->
 TE.vtyp sink(view_types view)=Fuint 1 /\ Store.acc sink(lane_store view)=[::true].
Proof.
 move=> Member Left Right One.
 have[Typ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::]
 (view_types view)(lane_store view)sink _ (view_nodes view _ _ (member _ Member)) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ,Word. rewrite Left Right in Typ,Word.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Word.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite Left Right One or_one in Word.
 exact(conj Typ Word).
Qed.
Theorem response {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 46%num(lane_store view)=[::true] -> Store.acc 211%num(lane_store view)=[::true] ->
 Store.acc 3506%num(lane_store view)=[::true].
Proof.
 move=> Ready Valid.
 have T46:=typed view 46%num ltac:(unfold fields; by left).
 have T211:=typed view 211%num ltac:(unfold fields; right; by left).
 have T3432:=typed view 3432%num ltac:(unfold fields; right; right; by left).
 have T3430:=typed view 3430%num ltac:(unfold fields; right; right; right; by left).
 have Member:List.In (@Snode VarOrder.T 3508%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 46%num)(@Eref VarOrder.T 211%num)))statements.
 { unfold statements; by left. }
 have[Typ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::]
 (view_types view)(lane_store view)3508%num _ (view_nodes view _ _ (member _ Member)) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ,Word. rewrite T46 T211 in Typ,Word.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Word.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite T46 T211 Ready Valid in Word.
 change(Store.acc 3508%num(lane_store view)=[::true])in Word.
 have[T3507 W3507]:=or_step view 3507%num 3508%num 3432%num
 ltac:(unfold statements; right; by left) Typ T3432 Word.
 have[_ W3506]:=or_step view 3506%num 3507%num 3430%num
 ltac:(unfold statements; right; right; by left) T3507 T3430 W3507.
 exact W3506.
Qed.
Print Assumptions response.
End FakeCacheRelease.
