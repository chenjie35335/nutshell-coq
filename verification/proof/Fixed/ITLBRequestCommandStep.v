From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring.
Module ITLBRequestCommandStep.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition positions : seq nat := [::9548;96659].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_9548;lo_module_0_stmt_96659].
Definition pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end.
Lemma selected_statements : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute; reflexivity. Qed.
Lemma checked : all pending_filter statements.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma member st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> InList. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Present := InList. rewrite -selected_statements in Present.
   apply (selected_nth_member (@Sskip VarOrder.T) _ positions); last exact Present.
   move=> i I. exact (N.all_list_member _ _ _ _ bounds I).
 - exact (N.all_list_member _ _ _ _ checked InList).
Qed.
Definition fields : seq(VarOrder.T*nat):=[::(81931%num,4);(198%num,4);(5703%num,4)].
Lemma wires : all(fun p=>check_wire S.table S.base p.1 p.2)fields.
Proof. vm_compute; reflexivity. Qed.
Lemma input_path : chain S.table S.base regs 4 198%num 81931%num [::102777;15704].
Proof. vm_compute; reflexivity. Qed.
Lemma output_path : chain S.table S.base regs 4 5762%num 5703%num [::96768].
Proof. vm_compute; reflexivity. Qed.
Lemma literal_member : List.In (@Sfcnct VarOrder.T 81931%num (@Econst VarOrder.T(Fuint 4)(zeros 4))) statements.
Proof. unfold statements; by left. Qed.
Lemma select_member : List.In (@Snode VarOrder.T 5702%num (@Emux VarOrder.T (@Eref VarOrder.T 5860%num)
 (@Eref VarOrder.T 198%num)(@Eref VarOrder.T 5703%num))) statements.
Proof. unfold statements; right; by left. Qed.
Lemma typed {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) id :
 List.In(id,4)fields -> TE.vtyp id(view_types view)=Fuint 4.
Proof. move=> M. exact(wire(ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)id 4 (N.all_list_member _ _ _ _ wires M)). Qed.
Theorem input_zero {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) : Store.acc 198%num(lane_store view)=zeros 4.
Proof.
 have Typ:=typed view 81931%num ltac:(unfold fields; by left).
 have[word[Value Saved]]:=view_connections view 81931%num (@Econst VarOrder.T(Fuint 4)(zeros 4))(member _ literal_member).
 change(Some(zeros 4)=Some word)in Value. injection Value as Eq.
 rewrite Typ -Eq in Saved.
 have Link:=path_value(ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)4 198%num 81931%num [::102777;15704] input_path.
 exact(Logic.eq_trans Link(f_equal(LoCircuit.LoCircuit.fit(Fuint 4))Saved)).
Qed.
Theorem zero {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 5703%num(lane_store view)=zeros 4 ->
 TE.vtyp 5702%num(view_types view)=Fuint 4 /\ Store.acc 5702%num(lane_store view)=zeros 4.
Proof.
 move=> OldZero.
 have InputType:=typed view 198%num ltac:(unfold fields; right; by left).
 have OldType:=typed view 5703%num ltac:(unfold fields; right; right; by left).
 have[Typ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::]
 (view_types view)(lane_store view)5702%num _ (view_nodes view _ _ (member _ select_member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ,Word. rewrite InputType OldType in Typ,Word.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Word.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite InputType OldType in Word.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 (input_zero view) OldZero in Word.
 split; first exact Typ.
 case Flag:(is_zero(Store.acc 5860%num(lane_store view)))in Word; exact Word.
Qed.
Print Assumptions input_zero.
Print Assumptions zero.
End ITLBRequestCommandStep.
