From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require QueuePacketWriteSemantics QueuePacketMux QueueSlot0ValidIf BooleanNodeZero.
From NutProof Require IMCExceptionIFaultSource IMCExceptionIFaultBindings.
Module IMCExceptionIFaultStep.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionIFaultBindings.IMCExceptionIFaultBindings.
Local Opaque lo_module_0_stmts C.pending C.type_env TE.vtyp.
Definition good (k:lane) (word:bits) : Prop :=
 match k with Tail=>size word = 2 | _=>word=[::false] end.
Definition safe (s:Store.t) := forall k, good k (Store.acc (target k) s).
Lemma index_word (word:bits) : size word = 2 ->
 exists slot, slot < 4 /\ word=from_nat 2 slot.
Proof.
 destruct word as [|lo [|hi [|b t]]]; try discriminate.
 move=> _. destruct lo,hi.
 - exists 3. split;reflexivity.
 - exists 1. split;reflexivity.
 - exists 2. split;reflexivity.
 - exists 0. split;reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Local Notation te := (view_types view).
Local Notation next := (C.next_registers (view_state view)).
Definition low_bit id := TE.vtyp id te = Fuint 1 /\ Store.acc id wires = [::false].
Lemma mux_off sink cond lhs rhs :
 low_bit lhs -> low_bit rhs ->
 LoFormalExpr.LoFormalExpr.invalid_free cond = true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te wires
   sink (@Emux VarOrder.T cond (@Eref VarOrder.T lhs) (@Eref VarOrder.T rhs)) ->
 low_bit sink.
Proof.
 move=> [TL L] [TR R] Free Eq.
 have [T E] := QueuePacketWriteSemantics.QueuePacketWriteSemantics.mux_node
   choices phase [::] te wires sink cond lhs rhs 1 TL TR Free Eq.
 split; first exact T. rewrite E R L.
 case: (is_zero (C.value cond wires te)); reflexivity.
Qed.
Lemma copy_off sink src :
 low_bit src ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te wires
   sink (@Eref VarOrder.T src) -> low_bit sink.
Proof.
 move=> [T V] E.
 have [U W] := QueuePacketWriteSemantics.QueuePacketWriteSemantics.ref_node
   choices phase [::] te wires sink src 1 T E.
 split; first exact U. rewrite W V. reflexivity.
Qed.
Lemma reset_off sink :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te wires
   sink (@Econst VarOrder.T (Fuint 1) [::false]) -> low_bit sink.
Proof.
 move=> E.
 exact (QueuePacketWriteSemantics.QueuePacketWriteSemantics.zero_node
   choices phase [::] te wires sink 1 E).
Qed.
Lemma reset_driver k ctrl lhs rhs :
 width k = 1 ->
 driver k = @Emux VarOrder.T (@Eref VarOrder.T ctrl) (@Eref VarOrder.T lhs) (@Eref VarOrder.T rhs) ->
 low_bit lhs -> low_bit rhs ->
 Store.acc (target k) next = [::false].
Proof.
 move=> Width D [TL L] [TR R].
 rewrite (next_value view k) Width D value_mux.
 cbn [LoFirrtl.type_of_fexpr]. rewrite TL TR !value_ref L R.
 case: (is_zero (Store.acc ctrl wires)); reflexivity.
Qed.
Hypothesis Old:safe wires.
Lemma reg_47677 : low_bit 47677%num.
Proof. exact (conj (field_type view 47677%num 1 Logic.eq_refl) (Old F0)). Qed.
Lemma reg_47560 : low_bit 47560%num.
Proof. exact (conj (field_type view 47560%num 1 Logic.eq_refl) (Old F1)). Qed.
Lemma reg_47443 : low_bit 47443%num.
Proof. exact (conj (field_type view 47443%num 1 Logic.eq_refl) (Old F2)). Qed.
Lemma reg_47326 : low_bit 47326%num.
Proof. exact (conj (field_type view 47326%num 1 Logic.eq_refl) (Old F3)). Qed.
Lemma reg_51282 : low_bit 51282%num.
Proof. exact (conj (field_type view 51282%num 1 Logic.eq_refl) (Old Saved)). Qed.
Lemma reg_46276 : low_bit 46276%num.
Proof. exact (conj (field_type view 46276%num 1 Logic.eq_refl) (Old Out)). Qed.
Lemma update_47677 : Store.acc 47677%num next = [::false].
Proof.
 have In : low_bit 48283%num := IMCExceptionIFaultSource.IMCExceptionIFaultSource.fetch_input view.
 have A := mux_off 48187%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (47263%num))) _ _ In reg_47677 Logic.eq_refl (view_nodes view 48187%num (@Emux VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (47263%num))) (@Eref VarOrder.T (48283%num)) (@Eref VarOrder.T (47677%num))) (statement 0 Logic.eq_refl)).
 have B := mux_off 47675%num (@Eref VarOrder.T 48096%num) _ _ A reg_47677 Logic.eq_refl (view_nodes view 47675%num (@Emux VarOrder.T (@Eref VarOrder.T (48096%num)) (@Eref VarOrder.T (48187%num)) (@Eref VarOrder.T (47677%num))) (statement 1 Logic.eq_refl)).
 have Z := reset_off 47951%num (view_nodes view 47951%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 2 Logic.eq_refl)).
 have D := copy_off 47676%num _ Z (view_nodes view 47676%num (@Eref VarOrder.T (47951%num)) (statement 3 Logic.eq_refl)).
 exact (reset_driver F0 46399%num 47676%num 47675%num Logic.eq_refl Logic.eq_refl D B).
Qed.
Lemma update_47560 : Store.acc 47560%num next = [::false].
Proof.
 have In : low_bit 48283%num := IMCExceptionIFaultSource.IMCExceptionIFaultSource.fetch_input view.
 have A := mux_off 48186%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (47263%num))) _ _ In reg_47560 Logic.eq_refl (view_nodes view 48186%num (@Emux VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (47263%num))) (@Eref VarOrder.T (48283%num)) (@Eref VarOrder.T (47560%num))) (statement 4 Logic.eq_refl)).
 have B := mux_off 47558%num (@Eref VarOrder.T 48096%num) _ _ A reg_47560 Logic.eq_refl (view_nodes view 47558%num (@Emux VarOrder.T (@Eref VarOrder.T (48096%num)) (@Eref VarOrder.T (48186%num)) (@Eref VarOrder.T (47560%num))) (statement 5 Logic.eq_refl)).
 have Z := reset_off 47912%num (view_nodes view 47912%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 6 Logic.eq_refl)).
 have D := copy_off 47559%num _ Z (view_nodes view 47559%num (@Eref VarOrder.T (47912%num)) (statement 7 Logic.eq_refl)).
 exact (reset_driver F1 46399%num 47559%num 47558%num Logic.eq_refl Logic.eq_refl D B).
Qed.
Lemma update_47443 : Store.acc 47443%num next = [::false].
Proof.
 have In : low_bit 48283%num := IMCExceptionIFaultSource.IMCExceptionIFaultSource.fetch_input view.
 have A := mux_off 48185%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (47263%num))) _ _ In reg_47443 Logic.eq_refl (view_nodes view 48185%num (@Emux VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (47263%num))) (@Eref VarOrder.T (48283%num)) (@Eref VarOrder.T (47443%num))) (statement 8 Logic.eq_refl)).
 have B := mux_off 47441%num (@Eref VarOrder.T 48096%num) _ _ A reg_47443 Logic.eq_refl (view_nodes view 47441%num (@Emux VarOrder.T (@Eref VarOrder.T (48096%num)) (@Eref VarOrder.T (48185%num)) (@Eref VarOrder.T (47443%num))) (statement 9 Logic.eq_refl)).
 have Z := reset_off 47873%num (view_nodes view 47873%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 10 Logic.eq_refl)).
 have D := copy_off 47442%num _ Z (view_nodes view 47442%num (@Eref VarOrder.T (47873%num)) (statement 11 Logic.eq_refl)).
 exact (reset_driver F2 46399%num 47442%num 47441%num Logic.eq_refl Logic.eq_refl D B).
Qed.
Lemma update_47326 : Store.acc 47326%num next = [::false].
Proof.
 have In : low_bit 48283%num := IMCExceptionIFaultSource.IMCExceptionIFaultSource.fetch_input view.
 have A := mux_off 48184%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (47263%num))) _ _ In reg_47326 Logic.eq_refl (view_nodes view 48184%num (@Emux VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (47263%num))) (@Eref VarOrder.T (48283%num)) (@Eref VarOrder.T (47326%num))) (statement 12 Logic.eq_refl)).
 have B := mux_off 47324%num (@Eref VarOrder.T 48096%num) _ _ A reg_47326 Logic.eq_refl (view_nodes view 47324%num (@Emux VarOrder.T (@Eref VarOrder.T (48096%num)) (@Eref VarOrder.T (48184%num)) (@Eref VarOrder.T (47326%num))) (statement 13 Logic.eq_refl)).
 have Z := reset_off 47834%num (view_nodes view 47834%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 14 Logic.eq_refl)).
 have D := copy_off 47325%num _ Z (view_nodes view 47325%num (@Eref VarOrder.T (47834%num)) (statement 15 Logic.eq_refl)).
 exact (reset_driver F3 46399%num 47325%num 47324%num Logic.eq_refl Logic.eq_refl D B).
Qed.
(* The invalid arm in slot zero is only used for a zero tail. *)
Lemma queue_output : low_bit 46532%num.
Proof.
 have [slot [Slot TailVal]] := index_word _ (Old Tail).
 change (Store.acc 47261%num wires=from_nat 2 slot) in TailVal.
 have Index := field_type view 47261%num 2 Logic.eq_refl.
 have [T0 W0] := reg_47677.
 have [T1 W1] := reg_47560.
 have [T2 W2] := reg_47443.
 have [T3 W3] := reg_47326.
 have E0 := (view_nodes view 48039%num (@Evalidif VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (47261%num))) (@Eref VarOrder.T (47677%num))) (statement 16 Logic.eq_refl)).
 have E1 := (view_nodes view 48038%num (@Emux VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (47261%num))) (@Eref VarOrder.T (47560%num)) (@Eref VarOrder.T (48039%num))) (statement 17 Logic.eq_refl)).
 have E2 := (view_nodes view 48037%num (@Emux VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (47261%num))) (@Eref VarOrder.T (47443%num)) (@Eref VarOrder.T (48038%num))) (statement 18 Logic.eq_refl)).
 have E3 := (view_nodes view 47795%num (@Emux VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (47261%num))) (@Eref VarOrder.T (47326%num)) (@Eref VarOrder.T (48037%num))) (statement 19 Logic.eq_refl)).
 have N0:=proj1 E0.
 cbn [LoFirrtl.type_of_fexpr] in N0. rewrite T0 in N0.
 have [N1 V1] := QueuePacketMux.QueuePacketMux.mux_value choices phase [::] te wires
   48038%num 47261%num 1 slot _ _ 1 Logic.eq_refl Slot Index TailVal T1 N0 E1.
 have [N2 V2] := QueuePacketMux.QueuePacketMux.mux_value choices phase [::] te wires
   48037%num 47261%num 2 slot _ _ 1 Logic.eq_refl Slot Index TailVal T2 N1 E2.
 have [N3 V3] := QueuePacketMux.QueuePacketMux.mux_value choices phase [::] te wires
   47795%num 47261%num 3 slot _ _ 1 Logic.eq_refl Slot Index TailVal T3 N2 E3.
 have Selected : low_bit 47795%num.
 { split; first exact N3.
   destruct slot as [|[|[|[|slot]]]]; try (cbn in Slot; discriminate).
   - have [_ V0] := QueueSlot0ValidIf.QueueSlot0ValidIf.index_zero_validif_value choices phase [::]
       te wires 48039%num 47261%num 47677%num 1 Index TailVal T0 E0.
     cbn -[C.fit] in V1,V2,V3. rewrite V3 V2 V1 V0 W0. reflexivity.
   - cbn -[C.fit] in V1,V2,V3. rewrite V3 V2 V1 W1. reflexivity.
   - cbn -[C.fit] in V2,V3. rewrite V3 V2 W2. reflexivity.
   - cbn -[C.fit] in V3. rewrite V3 W3. reflexivity. }
 have [_ Value] := copy_off 47754%num _ Selected (view_nodes view 47754%num (@Eref VarOrder.T (47795%num)) (statement 20 Logic.eq_refl)).
 split; first exact (field_type view 46532%num 1 Logic.eq_refl).
 rewrite (lane_reference_connection view 46532%num 46531%num 1 (statement 22 Logic.eq_refl) (field_type view 46532%num 1 Logic.eq_refl)) (lane_reference_connection view 46531%num 47754%num 1 (statement 21 Logic.eq_refl) (field_type view 46531%num 1 Logic.eq_refl)) Value. reflexivity.
Qed.
Lemma saved_next : Store.acc 51282%num next = [::false].
Proof.
 have V46532 := queue_output. have V51282 := reg_51282.
 have V51418 := mux_off 51418%num (@Eref VarOrder.T 51424%num) _ _ V46532 V51282 Logic.eq_refl (view_nodes view 51418%num (@Emux VarOrder.T (@Eref VarOrder.T (51424%num)) (@Eref VarOrder.T (46532%num)) (@Eref VarOrder.T (51282%num))) (statement 23 Logic.eq_refl)).
 have V51347 := mux_off 51347%num (@Eref VarOrder.T 51419%num) _ _ V46532 V51418 Logic.eq_refl (view_nodes view 51347%num (@Emux VarOrder.T (@Eref VarOrder.T (51419%num)) (@Eref VarOrder.T (46532%num)) (@Eref VarOrder.T (51418%num))) (statement 24 Logic.eq_refl)).
 have V51390 := mux_off 51390%num (@Eref VarOrder.T 51397%num) _ _ V46532 V51282 Logic.eq_refl (view_nodes view 51390%num (@Emux VarOrder.T (@Eref VarOrder.T (51397%num)) (@Eref VarOrder.T (46532%num)) (@Eref VarOrder.T (51282%num))) (statement 25 Logic.eq_refl)).
 have V51364 := mux_off 51364%num (@Eref VarOrder.T 51391%num) _ _ V46532 V51390 Logic.eq_refl (view_nodes view 51364%num (@Emux VarOrder.T (@Eref VarOrder.T (51391%num)) (@Eref VarOrder.T (46532%num)) (@Eref VarOrder.T (51390%num))) (statement 26 Logic.eq_refl)).
 have V51346 := mux_off 51346%num (@Eref VarOrder.T 51363%num) _ _ V51364 V51282 Logic.eq_refl (view_nodes view 51346%num (@Emux VarOrder.T (@Eref VarOrder.T (51363%num)) (@Eref VarOrder.T (51364%num)) (@Eref VarOrder.T (51282%num))) (statement 27 Logic.eq_refl)).
 have V51335 := mux_off 51335%num (@Eref VarOrder.T 51345%num) _ _ V51347 V51346 Logic.eq_refl (view_nodes view 51335%num (@Emux VarOrder.T (@Eref VarOrder.T (51345%num)) (@Eref VarOrder.T (51347%num)) (@Eref VarOrder.T (51346%num))) (statement 28 Logic.eq_refl)).
 have V51281 := mux_off 51281%num (@Eref VarOrder.T 51334%num) _ _ V51335 V51282 Logic.eq_refl (view_nodes view 51281%num (@Emux VarOrder.T (@Eref VarOrder.T (51334%num)) (@Eref VarOrder.T (51335%num)) (@Eref VarOrder.T (51282%num))) (statement 29 Logic.eq_refl)).
 have [T V] := V51281.
 have Next := next_value view Saved.
 cbn [driver target width] in Next.
 rewrite value_mux in Next. cbn [LoFirrtl.type_of_fexpr] in Next.
 rewrite T !value_ref value_literal V in Next.
 rewrite Next. case: (is_zero (Store.acc 46571%num wires)); reflexivity.
Qed.

Lemma buffer_output : low_bit 47235%num.
Proof.
 have [TA A] := queue_output. have [TB B] := reg_51282.
 have TL:TE.vtyp 51311%num te=Fuint 1 := proj1 (view_nodes view 51311%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51294%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) (statement 30 Logic.eq_refl)).
 have TR:TE.vtyp 51310%num te=Fuint 1 := proj1 (view_nodes view 51310%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51294%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true])) (statement 31 Logic.eq_refl)).
 have T := proj1 (view_nodes view 51309%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (51311%num)) (@Eref VarOrder.T (51310%num))) (statement 32 Logic.eq_refl)).
 cbn [LoFirrtl.type_of_fexpr] in T. rewrite TL TR in T.
 change (TE.vtyp 51309%num te=Fuint 1) in T.
 have Gate := (view_nodes view 51308%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (51282%num)) (@Eref VarOrder.T (51309%num))) (statement 33 Logic.eq_refl)).
 have Tg := proj1 Gate. cbn [LoFirrtl.type_of_fexpr] in Tg. rewrite TB T in Tg.
 change (TE.vtyp 51308%num te=Fuint 1) in Tg.
 have G := BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te wires
   51308%num 51282%num 51309%num TB T (or_introl B) Gate.
 have O := BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] te wires
   51297%num 46532%num 51308%num TA Tg A G (view_nodes view 51297%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46532%num)) (@Eref VarOrder.T (51308%num))) (statement 34 Logic.eq_refl)).
 split; first exact (field_type view 47235%num 1 Logic.eq_refl).
 rewrite (lane_reference_connection view 47235%num 51297%num 1 (statement 35 Logic.eq_refl) (field_type view 47235%num 1 Logic.eq_refl)) O. reflexivity.
Qed.
Lemma captured_next : Store.acc 46276%num next = [::false].
Proof.
 have [_ Value] := mux_off 46275%num (@Eref VarOrder.T 47215%num) _ _
    buffer_output reg_46276 Logic.eq_refl (view_nodes view 46275%num (@Emux VarOrder.T (@Eref VarOrder.T (47215%num)) (@Eref VarOrder.T (47235%num)) (@Eref VarOrder.T (46276%num))) (statement 36 Logic.eq_refl)).
 have Next := next_value view Out. cbn [driver target width] in Next.
 rewrite Next value_ref Value. reflexivity.
Qed.

Theorem preserves : safe next.
Proof.
 move=> k. destruct k.
 - exact update_47677.
 - exact update_47560.
 - exact update_47443.
 - exact update_47326.
 - exact saved_next.
 - exact captured_next.
 - change (size (Store.acc (target Tail) next) = 2).
   by rewrite (next_value view Tail) fit_uint_low size_low.
Qed.
End Actual.
End IMCExceptionIFaultStep.
