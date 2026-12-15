From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
Module RFPendingEffectSemantics.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* The physical driver always fits its old-value hold branch. No old RF
   width is assumed here; width preservation can follow from this contract. *)
Theorem register_transition_fitted p choices phase path te store word :
 List.Forall (node_equation choices phase path te store) (cone p) ->
 TE.vtyp (rf_register p) te = Fuint 64 ->
 TE.vtyp (rf_destination p) te = Fuint 5 ->
 size (Store.acc (rf_destination p) store) = 5 ->
 size (rf_literal p) = rf_literal_width p ->
 rf_literal_width p <= 5 ->
 zext (5 - rf_literal_width p) (rf_literal p) = from_nat 5 (rf_index p) ->
 F.formal_value choices phase path (F.ConnectionBody (rf_register p)) (driver p) store te = Some word ->
 C.fit (Fuint 64) word =
 (if is_zero (Store.acc (rf_reset p) store) then
    if is_zero (Store.acc (rf_write_enable p) store) then C.fit (Fuint 64) (Store.acc (rf_register p) store)
    else if Store.acc (rf_destination p) store == from_nat 5 (rf_index p)
         then C.fit (Fuint 64) (Store.acc (rf_write_data p) store)
         else C.fit (Fuint 64) (Store.acc (rf_register p) store)
  else from_nat 64 0).
Proof.
 move=> Equations RegisterType DestinationType DestinationWidth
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
   + by rewrite !fit_idempotent.
   + rewrite V2. case Match: (Store.acc (rf_destination p) store == from_nat 5 (rf_index p)).
     * by rewrite !fit_idempotent.
     * by rewrite !fit_idempotent.
 - rewrite V4. reflexivity.
Qed.
Print Assumptions register_transition_fitted.
End RFPendingEffectSemantics.
