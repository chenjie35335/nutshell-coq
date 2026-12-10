From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTInstructionClassPriority DUTClassInputConditions DecoderPrioritySemantics.
Module DUTClassBitPatternTags.
Definition tags : seq nat := [::4;4;4;4;4;4;4;4;4;5;5;5;5;5;5;5;5;5;5;6;6;7;4;1;1;1;1;1;1;4;4;4;4;4;2;2;2;4;4;4;4;5;5;5;5;5;4;4;2;4;5;5;5;5;5;5;5;5;5;5;5;5;5;0;4;4;4;2;2;4;4;4;4;4;4;4;4;4;5;5;5;5;5;5;7;1;1;4;4;4;4;5;4;4;5;2;2;4;4;4;2;4;4;5;4;4;15;15;5;5;5;5;5;5;5;5;5;4;4;4;4;4;4;1].
Definition pairs second := zip (DUTClassMaskConditions.DUTClassMaskConditions.entries second) tags.
Definition signal_rows second := map (fun pair=>(DUTClassMaskConditions.DUTClassMaskConditions.condition_node pair.1,pair.2)) (pairs second).
Definition decode second word := foldr (fun pair rest=>if DUTClassMaskConditions.DUTClassMaskConditions.matches pair.1 word then pair.2 else rest) 0 (pairs second).
Lemma lane_independent second word : decode second word=decode false word.
Proof. destruct second; reflexivity. Qed.
Lemma rows_0 : DUTInstructionClassPriority.DUTInstructionClassPriority.rows0=signal_rows false.
Proof. reflexivity. Qed.
Lemma rows_1 : DUTInstructionClassPriority.DUTInstructionClassPriority.rows1=signal_rows true.
Proof. reflexivity. Qed.
Lemma zip_left {A B:Type} (xs:seq A) (ys:seq B) a b : List.In (a,b) (zip xs ys) -> List.In a xs.
Proof.
 elim:xs ys=>[|x xs IH] [|y ys]; simpl; try contradiction.
 intros [Equal|Member].
 - inversion Equal. left. reflexivity.
 - right. exact (IH ys Member).
Qed.
Lemma priority_matches pairs store word :
 (forall e tag,List.In (e,tag) pairs -> Store.acc (DUTClassMaskConditions.DUTClassMaskConditions.condition_node e) store=[::DUTClassMaskConditions.DUTClassMaskConditions.matches e word]) ->
 DUTInstructionClassPriority.DUTInstructionClassPriority.priority (map (fun pair=>(DUTClassMaskConditions.DUTClassMaskConditions.condition_node pair.1,pair.2)) pairs) store=
 foldr (fun pair rest=>if DUTClassMaskConditions.DUTClassMaskConditions.matches pair.1 word then pair.2 else rest) 0 pairs.
Proof.
 elim:pairs=>[|[e tag] tail IH]; first reflexivity.
 intro Conditions.
 have Head:=Conditions e tag (or_introl Logic.eq_refl).
 have Rest:(forall e' tag',List.In (e',tag') tail -> Store.acc (DUTClassMaskConditions.DUTClassMaskConditions.condition_node e') store=[::DUTClassMaskConditions.DUTClassMaskConditions.matches e' word]).
 { intros e' tag' Member. exact (Conditions e' tag' (or_intror Member)). }
 change ((if is_zero (Store.acc (DUTClassMaskConditions.DUTClassMaskConditions.condition_node e) store) then DUTInstructionClassPriority.DUTInstructionClassPriority.priority (map (fun pair=>(DUTClassMaskConditions.DUTClassMaskConditions.condition_node pair.1,pair.2)) tail) store else tag)=
 (if DUTClassMaskConditions.DUTClassMaskConditions.matches e word then tag else foldr (fun pair rest=>if DUTClassMaskConditions.DUTClassMaskConditions.matches pair.1 word then pair.2 else rest) 0 tail)).
 rewrite Head (IH Rest). destruct (DUTClassMaskConditions.DUTClassMaskConditions.matches e word); reflexivity.
Qed.
Lemma actual_priority {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 DUTInstructionClassPriority.DUTInstructionClassPriority.priority (signal_rows second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 decode second (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply priority_matches. intros e tag Member.
 apply DUTClassInputConditions.DUTClassInputConditions.actual_input_condition.
 exact (zip_left _ _ _ _ Member).
Qed.
Definition decoded_id second : VarOrder.T := if second then (49273%num) else (50658%num).
Definition class_id second : VarOrder.T := if second then (48580%num) else (49965%num).
Definition fault_id second : VarOrder.T := if second then (49274%num) else (50659%num).
Theorem actual_decoded_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 Store.acc (decoded_id second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 from_nat 4 (decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 destruct second; unfold decoded_id.
 - rewrite (DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_1 view) rows_1 (actual_priority view true) lane_independent. reflexivity.
 - rewrite (DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view) rows_0 (actual_priority view false). reflexivity.
Qed.
Lemma head_type_certificate : TypeFlowCertificates.check_type_targets [::50658%num;49273%num] (Fuint 4) (TypeFlowCertificates.propagate_node_types DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes (TypeFlowCertificates.frontier_type_table [::]))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma head_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (decoded_id second) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
Proof.
 apply (TypeFlowCertificates.checked_type_targets_sound [::] DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes [::50658%num;49273%num] (Fuint 4) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - exact (DUTDecoderTableBindings.DUTDecoderTableBindings.type_equations view).
 - exact head_type_certificate.
 - destruct second; [right; left|left]; reflexivity.
Qed.
Definition effective_class second store := if is_zero (Store.acc (fault_id second) store) then decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store) else 0.
Theorem actual_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 Store.acc (class_id second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 (effective_class second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have HeadType:=head_type view second. have HeadValue:=actual_decoded_class view second.
 destruct second.
 - have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (48580%num) (@Emux VarOrder.T (@Eref VarOrder.T (49274%num)) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (49273%num)))
   ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes 387 (erefl true))).
   have [_ Value]:=DecoderPrioritySemantics.DecoderPrioritySemantics.mux_constant_reference choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48580%num) (49274%num) (49273%num) 4 1 [::false] 0 _ (erefl true) Logic.eq_refl Logic.eq_refl HeadType HeadValue Equation.
   exact Value.
 - have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (49965%num) (@Emux VarOrder.T (@Eref VarOrder.T (50659%num)) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (50658%num)))
   ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes 262 (erefl true))).
   have [_ Value]:=DecoderPrioritySemantics.DecoderPrioritySemantics.mux_constant_reference choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (49965%num) (50659%num) (50658%num) 4 1 [::false] 0 _ (erefl true) Logic.eq_refl Logic.eq_refl HeadType HeadValue Equation.
   exact Value.
Qed.
Print Assumptions actual_decoded_class.
Print Assumptions actual_class.
End DUTClassBitPatternTags.
