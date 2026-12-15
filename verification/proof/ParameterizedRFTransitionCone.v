From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts.

(* This file intentionally has no generated-model dependency.  A separate
   certificate must bind the parameterized nodes and register driver to the
   actual circuit.  Architectural x0 is not a physical-RF invariant. *)
Module ParameterizedRFTransitionCone.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.


Record lane_parameters := {
 rf_register : VarOrder.T;
 rf_extract : VarOrder.T;
 rf_data_alias : VarOrder.T;
 rf_select : VarOrder.T;
 rf_gate : VarOrder.T;
 rf_zero : VarOrder.T;
 rf_reset : VarOrder.T;
 rf_write_enable : VarOrder.T;
 rf_destination : VarOrder.T;
 rf_write_data : VarOrder.T;
 rf_index : nat;
 rf_literal_width : nat;
 rf_literal : bits
}.
Definition comparison p : fexpr VarOrder.T :=
 @Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint (rf_literal_width p)) (rf_literal p))
   (@Eref VarOrder.T (rf_destination p)).
Definition driver p : fexpr VarOrder.T :=
 @Emux VarOrder.T (@Eref VarOrder.T (rf_reset p)) (@Eref VarOrder.T (rf_zero p)) (@Eref VarOrder.T (rf_gate p)).
Definition cone p : seq C.stmt := [::
 @Snode VarOrder.T (rf_extract p) (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (rf_write_data p)));
 @Snode VarOrder.T (rf_data_alias p) (@Eref VarOrder.T (rf_extract p));
 @Snode VarOrder.T (rf_select p) (@Emux VarOrder.T (comparison p) (@Eref VarOrder.T (rf_data_alias p)) (@Eref VarOrder.T (rf_register p)));
 @Snode VarOrder.T (rf_gate p) (@Emux VarOrder.T (@Eref VarOrder.T (rf_write_enable p)) (@Eref VarOrder.T (rf_select p)) (@Eref VarOrder.T (rf_register p)));
 @Snode VarOrder.T (rf_zero p) (@Econst VarOrder.T (Fuint 64) (from_nat 64 0))].
Definition node_equation choices phase path te store st := match st with
 | Snode sink body => firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body
 | _ => False end.

Lemma fit_at_width width word : size word = width -> C.fit (Fuint width) word = word.
Proof.
 move=> Width. rewrite /C.fit /= Width subnn zext0.
 apply take_oversize. by rewrite Width.
Qed.
Lemma fit_uint_low width word : C.fit (Fuint width) word = low width word.
Proof.
 case/orP: (leq_total width (size word)) => Bounds.
 - have Sub : (width - size word = 0)%nat by apply/eqP; rewrite subn_eq0.
   by rewrite /C.fit /= Sub zext0 /low Sub zeros0 cats0.
 - rewrite (low_oversize Bounds) /C.fit /=.
   rewrite take_oversize; [reflexivity|].
   by rewrite size_zext (subnKC Bounds).
Qed.
Lemma fit_idempotent width word :
 C.fit (Fuint width) (C.fit (Fuint width) word) = C.fit (Fuint width) word.
Proof. apply fit_at_width. by rewrite fit_uint_low size_low. Qed.
Lemma value_ref identifier store te : C.value (@Eref VarOrder.T identifier) store te = Store.acc identifier store.
Proof. reflexivity. Qed.
Lemma value_literal width word store te :
 C.value (@Econst VarOrder.T (Fuint width) word) store te = zext (width - size word) word.
Proof. reflexivity. Qed.
Lemma value_mux condition left right store te :
 C.value (@Emux VarOrder.T condition left right) store te =
 match firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr left te,firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr right te with
 | Fuint a,Fuint b => if ~~is_zero(C.value condition store te)
   then zext (Nat.max a b-a) (C.value left store te)
   else zext (Nat.max a b-b) (C.value right store te)
 | Fsint a,Fsint b => if ~~is_zero(C.value condition store te)
   then sext (Nat.max a b-a) (C.value left store te)
   else sext (Nat.max a b-b) (C.value right store te)
 | _,_ => [::] end.
Proof.
 unfold C.value. simpl.
 destruct (expression_without_memory_preserves_register_store condition Store.empty store te) as [cv EC].
 destruct (expression_without_memory_preserves_register_store left Store.empty store te) as [lv EL].
 destruct (expression_without_memory_preserves_register_store right Store.empty store te) as [rv ER].
 rewrite EC EL ER. destruct (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr left te); destruct (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr right te); reflexivity.
Qed.
Lemma value_mux64 condition left right store te :
 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr left te = Fuint 64 -> firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr right te = Fuint 64 ->
 C.value (@Emux VarOrder.T condition left right) store te =
 if is_zero(C.value condition store te) then C.value right store te else C.value left store te.
Proof.
 move=> Left Right. rewrite value_mux Left Right.
 change ((if ~~is_zero(C.value condition store te)
   then zext 0 (C.value left store te) else zext 0 (C.value right store te)) =
   if is_zero(C.value condition store te) then C.value right store te else C.value left store te).
 rewrite !zext0. by case: (is_zero _).
Qed.
Lemma node_legacy choices phase path te store sink body :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body ->
 F.invalid_free body = true ->
 TE.vtyp sink te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te /\
 Store.acc sink store = C.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) (C.value body store te).
Proof.
 move=> [Typ [word [Value Sink]]] Free. split; first exact Typ.
 rewrite (F.invalid_free_value _ choices phase path (F.NodeBody sink) store te Free) in Value.
 inversion Value; subst word. exact Sink.
Qed.

(* Each literal normalization condition is a finite certificate, not a
   behavioral equality between DUT and reference-model values. *)
Lemma comparison_normalized p te store :
 TE.vtyp (rf_destination p) te = Fuint 5 ->
 size (Store.acc (rf_destination p) store) = 5 ->
 size (rf_literal p) = rf_literal_width p ->
 rf_literal_width p <= 5 ->
 zext (5 - rf_literal_width p) (rf_literal p) = from_nat 5 (rf_index p) ->
 C.value (comparison p) store te =
 [:: Store.acc (rf_destination p) store == from_nat 5 (rf_index p)].
Proof.
 move=> DestType DestWidth LiteralWidth Bound Encoding.
 rewrite /comparison value_binary. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr].
 rewrite DestType value_ref value_literal LiteralWidth subnn zext0.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_bcmp].
 rewrite LiteralWidth DestWidth (maxn_idPr Bound) subnn zext0 Encoding eq_sym.
 reflexivity.
Qed.

Theorem register_transition p choices phase path te store word :
 List.Forall (node_equation choices phase path te store) (cone p) ->
 TE.vtyp (rf_register p) te = Fuint 64 ->
 size (Store.acc (rf_register p) store) = 64 ->
 TE.vtyp (rf_destination p) te = Fuint 5 ->
 size (Store.acc (rf_destination p) store) = 5 ->
 size (rf_literal p) = rf_literal_width p ->
 rf_literal_width p <= 5 ->
 zext (5 - rf_literal_width p) (rf_literal p) = from_nat 5 (rf_index p) ->
 F.formal_value choices phase path (F.ConnectionBody (rf_register p)) (driver p) store te = Some word ->
 C.fit (Fuint 64) word =
 (if is_zero (Store.acc (rf_reset p) store) then
    if is_zero (Store.acc (rf_write_enable p) store) then Store.acc (rf_register p) store
    else if Store.acc (rf_destination p) store == from_nat 5 (rf_index p)
         then C.fit (Fuint 64) (Store.acc (rf_write_data p) store)
         else Store.acc (rf_register p) store
  else from_nat 64 0).
Proof.
 move=> Equations RegisterType RegisterWidth DestinationType DestinationWidth
   LiteralWidth Bound Encoding Driver.
 inversion Equations as [|a0 l0 E0 Tail0]; subst.
 inversion Tail0 as [|a1 l1 E1 Tail1]; subst.
 inversion Tail1 as [|a2 l2 E2 Tail2]; subst.
 inversion Tail2 as [|a3 l3 E3 Tail3]; subst.
 inversion Tail3 as [|a4 l4 E4 Tail4]; subst.
 have [T0 V0] := node_legacy choices phase path te store _ _ E0 Logic.eq_refl.
 have [T1 V1] := node_legacy choices phase path te store _ _ E1 Logic.eq_refl.
 have [T2 V2] := node_legacy choices phase path te store _ _ E2 Logic.eq_refl.
 have [T3 V3] := node_legacy choices phase path te store _ _ E3 Logic.eq_refl.
 have [T4 V4] := node_legacy choices phase path te store _ _ E4 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0,T1,T2,T3,T4,V0,V1,V2,V3,V4.
 rewrite T0 in T1,V1. rewrite T1 RegisterType in T2,V2.
 rewrite T2 RegisterType in T3,V3.
 change (Store.acc (rf_extract p) store = C.fit (Fuint 64)
   (extract 63 0 (Store.acc (rf_write_data p) store))) in V0.
 have Extract word0 : extract 63 0 word0 = low 64 word0.
 { change (high 64 (low 64 word0) = low 64 word0).
   rewrite -{1}(size_low 64 word0). exact (high_size _). }
 rewrite Extract in V0.
 have LowWidth : size (low 64 (Store.acc (rf_write_data p) store)) = 64 by apply size_low.
 rewrite (fit_at_width _ _ LowWidth) -fit_uint_low in V0.
 rewrite value_ref V0 fit_idempotent in V1.
 have Compare := comparison_normalized p te store DestinationType DestinationWidth LiteralWidth Bound Encoding.
 rewrite (value_mux64 (comparison p) (@Eref VarOrder.T (rf_data_alias p)) (@Eref VarOrder.T (rf_register p)) store te T1 RegisterType) Compare !value_ref V1 in V2.
 rewrite (value_mux64 (@Eref VarOrder.T (rf_write_enable p)) (@Eref VarOrder.T (rf_select p)) (@Eref VarOrder.T (rf_register p)) store te T2 RegisterType) !value_ref in V3.
 change (Store.acc (rf_zero p) store = from_nat 64 0) in V4.
 rewrite (F.invalid_free_value (driver p) choices phase path
   (F.ConnectionBody (rf_register p)) store te Logic.eq_refl) in Driver.
 inversion Driver; subst word. clear Driver.
 rewrite /driver (value_mux64 (@Eref VarOrder.T (rf_reset p)) (@Eref VarOrder.T (rf_zero p)) (@Eref VarOrder.T (rf_gate p)) store te T4 T3) !value_ref.
 case Reset: (is_zero (Store.acc (rf_reset p) store)).
 - rewrite V3. case Write: (is_zero (Store.acc (rf_write_enable p) store)).
   + by rewrite fit_idempotent (fit_at_width _ _ RegisterWidth).
   + rewrite V2. case Match: (Store.acc (rf_destination p) store == from_nat 5 (rf_index p)).
     * by rewrite !fit_idempotent.
     * by rewrite !fit_idempotent (fit_at_width _ _ RegisterWidth).
 - rewrite V4. reflexivity.
Qed.
Print Assumptions comparison_normalized.
Print Assumptions register_transition.
End ParameterizedRFTransitionCone.
