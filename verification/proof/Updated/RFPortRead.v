From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import RFReadComparison LoExpressionFacts.
From NutUpdated Require Import RFPortCertificates RFPortRegister RFPortTransition TLBExecution.
Import ActualFlatEdgeView ActualRegisterLane DUTRFSharedMetadata DUTRFSharedTransitionView.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module DUTRFIndexedReadCore.
Definition indices : seq nat := iota 1 31.
Definition bank_register index : VarOrder.T := N.of_nat (81169 - 3*index).
Definition read_index right : VarOrder.T := if right then (8498%num) else (8499%num).
Definition read_output right : VarOrder.T := if right then (81297%num) else (81348%num).
Definition mux_identifier right index : VarOrder.T :=
 N.of_nat ((if right then 81330 else 81381) - index).
Definition literal_width index :=
 if index < 2 then 1 else if index < 4 then 2 else
 if index < 8 then 3 else if index < 16 then 4 else 5.
Definition read_parameters right index : ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.lane_parameters := {|
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_extract := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_data_alias := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_select := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_gate := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_zero := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination := read_index right;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index := index;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width := literal_width index;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal := from_nat (literal_width index) index |}.
Definition zero_guard right : VarOrder.T := if right then (81298%num) else (81349%num).
Definition gated_output right : VarOrder.T := if right then (81293%num) else (81343%num).
Lemma iota_contains n count start :
 Nat.le start n -> Nat.lt n (Nat.add start count) -> List.In n (iota start count).
Proof.
 revert start. induction count as [|count IH]; intros start Lower Upper; first lia.
 cbn [iota]. destruct (Nat.eq_dec start n) as [Same|Different].
 - left. exact Same.
 - right. apply IH; lia.
Qed.

Lemma zero_comparison_value te store source index :
 TE.vtyp source te = Fuint 5 -> Store.acc source store = from_nat 5 index -> index < 32 ->
 LoCircuit.LoCircuit.value
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T source)
   (@Econst VarOrder.T (Fuint 1) [::false])) store te = [::index == 0].
Proof.
 intros SourceType Value Bound.
 rewrite LoExpressionFacts.value_binary.
 cbn [LoFirrtl.type_of_fexpr].
 rewrite SourceType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Value.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite size_from_nat.
 change ([::from_nat 5 index == from_nat 5 0] = [::index == 0]).
 by rewrite (RFReadComparison.RFReadComparison.encoded_five_equal index 0 Bound Logic.eq_refl).
Qed.

Definition literal_check index :=
 (size (from_nat (literal_width index) index) == literal_width index) &&
 (literal_width index <= 5) &&
 (zext (5-literal_width index) (from_nat (literal_width index) index) == from_nat 5 index) &&
 (index < 32).
Lemma literal_checks : all literal_check indices = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds : all (fun index => index < 32) indices = true.
Proof. vm_compute. reflexivity. Qed.

(* Both 31-stage decoders share one positional certificate. Their initial
   validif is permitted to be symbolic, since x0 is gated afterwards. *)
Definition mux_body right n :=
 @Emux VarOrder.T (comparison (read_parameters right n))
   (@Eref VarOrder.T (bank_register n)) (@Eref VarOrder.T (mux_identifier right n.-1)).
Definition guard_body right := @Eprim_binop VarOrder.T (Bcomp Beq)
  (@Eref VarOrder.T (read_index right)) (@Econst VarOrder.T (Fuint 1) [::false]).
Definition first_body right := @Evalidif VarOrder.T (comparison (read_parameters right 0))
  (@Eref VarOrder.T (bank_register 0)).
Definition last_body right := @Eref VarOrder.T (mux_identifier right 31).
Definition gate_body right := @Emux VarOrder.T (@Eref VarOrder.T (zero_guard right))
  (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (read_output right)).
Definition items right :=
 [::@Snode VarOrder.T (zero_guard right) (guard_body right);
    @Snode VarOrder.T (mux_identifier right 0) (first_body right);
    @Snode VarOrder.T (read_output right) (last_body right);
    @Snode VarOrder.T (gated_output right) (gate_body right)] ++
 map (fun n => @Snode VarOrder.T (mux_identifier right n) (mux_body right n)) indices.
Definition positions (right:bool) :=
 let pos := if right then 16608 else 16558 in
 [::pos.-1;pos;pos + 32;pos + 33] ++ map (fun n => pos + n) indices.
Lemma read_ast right : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) (positions right) = items right.
Proof. destruct right; vm_compute; reflexivity. Qed.
Lemma read_bounds right : all (fun n => n < size lo_module_0_stmts) (positions right).
Proof. destruct right; vm_compute; reflexivity. Qed.
Lemma slot0_base : TE.vtyp (bank_register 0) (C.type_env lo_module_0_ports lo_module_0_stmts) = Fuint 64.
Proof. vm_compute. reflexivity. Qed.
Lemma slot0_frame :
 all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (bank_register 0)) lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp lanes.
Lemma read_node right v e : List.In (@Snode VarOrder.T v e) (items right) ->
 List.In (@Snode VarOrder.T v e) (C.pending lo_module_0_stmts).
Proof.
 move=> In. apply snode_is_pending.
 apply (selected_nth_member (@Sskip VarOrder.T) _ (positions right)).
 - move=> n M. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (read_bounds right) M).
 - by rewrite read_ast.
Qed.
Lemma shared_lane_read_register index width :
 bank_register index = ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register
   (DUTRFSharedMetadata.lane index width).
Proof. reflexivity. Qed.
(* The actual queue-to-ISU connections fit the source address to five bits;
   the caller need not supply a bounded index or a word-width assumption. *)
Section Port.
Context {choices phase previous inputs states} (view:edge_view choices phase previous inputs states).
Local Notation te := (view_types view).
Local Notation s := (lane_store view).
Lemma read_index_type right : TE.vtyp (read_index right) te = Fuint 5.
Proof.
 destruct right; apply (RFPortWires.wire view); unfold RFPortWires.wires;
   [do 2 right|right]; by left.
Qed.
Lemma actual_source_index right :
 let word := Store.acc (read_index right) (ActualRegisterLane.lane_store view) in
 to_nat word < 32 /\ word = from_nat 5 (to_nat word).
Proof.
 cbn zeta.
 have Width : size (Store.acc (read_index right)
   (ActualRegisterLane.lane_store view)) = 5.
 { have Connection : Store.acc (read_index right) (ActualRegisterLane.lane_store view) =
     LoCircuit.LoCircuit.fit (Fuint 5)
       (Store.acc (if right then (1206%num) else (1208%num))
         (ActualRegisterLane.lane_store view)).
   { destruct right.
     - exact (lane_reference_connection view 8498%num 1206%num 5
         (RFPortWires.pending lo_module_0_stmt_93952 ltac:(do 2 right; by left)) (read_index_type true)).
     - exact (lane_reference_connection view 8499%num 1208%num 5
         (RFPortWires.pending lo_module_0_stmt_93951 ltac:(right; by left)) (read_index_type false)). }
   rewrite Connection ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   reflexivity. }
 split.
 - have Bound := to_nat_bounded (Store.acc (read_index right)
     (ActualRegisterLane.lane_store view)).
   by rewrite Width in Bound.
 - have Encoding := from_nat_to_nat (Store.acc (read_index right)
     (ActualRegisterLane.lane_store view)).
   rewrite Width in Encoding. symmetry. exact Encoding.
Qed.

End Port.
End DUTRFIndexedReadCore.
