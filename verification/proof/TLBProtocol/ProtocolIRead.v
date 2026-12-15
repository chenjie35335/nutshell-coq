From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module ProtocolIRead.
Lemma fit_address a : size a = 32 -> C.fit (Fuint 64) (zext 32 a) = zext 32 a.
Proof. intro W. apply fit_at_width. rewrite size_zext W. reflexivity. Qed.
Lemma capture choices phase te s :
TE.vtyp (6000%num) te = Fuint 3 ->
TE.vtyp (5747%num) te = Fuint 64 ->
TE.vtyp (5789%num) te = Fuint 32 ->
TE.vtyp (5784%num) te = Fuint 1 ->
TE.vtyp (5749%num) te = Fuint 1 ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6719%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (6000%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6744%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (6000%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6761%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (6000%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5984%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5784%num)) (@Eref VarOrder.T (5749%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6796%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5784%num)) (@Eref VarOrder.T (5749%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6727%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6729%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6731%num)
  (@Econst VarOrder.T (Fuint 1) [:: false]) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6775%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6796%num)) (@Eref VarOrder.T (5747%num)) (@Eref VarOrder.T (6727%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6776%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6796%num)) (@Eref VarOrder.T (5789%num)) (@Eref VarOrder.T (6729%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6777%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6796%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (6731%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6753%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6761%num)) (@Eref VarOrder.T (6775%num)) (@Eref VarOrder.T (6727%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6754%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6761%num)) (@Eref VarOrder.T (6776%num)) (@Eref VarOrder.T (6729%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6755%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6761%num)) (@Eref VarOrder.T (6777%num)) (@Eref VarOrder.T (6731%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6726%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6744%num)) (@Eref VarOrder.T (6727%num)) (@Eref VarOrder.T (6753%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6728%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6744%num)) (@Eref VarOrder.T (6729%num)) (@Eref VarOrder.T (6754%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6730%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6744%num)) (@Eref VarOrder.T (6731%num)) (@Eref VarOrder.T (6755%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6290%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6719%num)) (@Eref VarOrder.T (6727%num)) (@Eref VarOrder.T (6726%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6291%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6719%num)) (@Eref VarOrder.T (6729%num)) (@Eref VarOrder.T (6728%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (6292%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6719%num)) (@Eref VarOrder.T (6731%num)) (@Eref VarOrder.T (6730%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5977%num)
  (@Eref VarOrder.T (6290%num)) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5980%num)
  (@Eref VarOrder.T (6291%num)) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5982%num)
  (@Eref VarOrder.T (6292%num)) ->
 size (Store.acc (5789%num) s) = 32 ->
 TE.vtyp (5984%num) te = Fuint 1 /\
 TE.vtyp (5977%num) te = Fuint 64 /\ TE.vtyp (5980%num) te = Fuint 64 /\ TE.vtyp (5982%num) te = Fuint 1 /\
 (is_zero (Store.acc (5984%num) s) = false ->
 Store.acc (6000%num) s = [::false;true;false] ->
 Store.acc (5977%num) s = C.fit (Fuint 64) (Store.acc (5747%num) s) /\
 Store.acc (5980%num) s = zext 32 (Store.acc (5789%num) s) /\
 Store.acc (5982%num) s = [::true]).
Proof.
 move=> T6000 T5747 T5789 T5784 T5749
 N6719 N6744 N6761 N5984 N6796 N6727 N6729 N6731 N6775 N6776 N6777 N6753 N6754 N6755 N6726 N6728 N6730 N6290 N6291 N6292 N5977 N5980 N5982 Width.
 have [T6719 V6719] := node_legacy choices phase [::] te s _ _ N6719 Logic.eq_refl.
 change (TE.vtyp (6719%num) te = Fuint 1) in T6719.
 have [T6744 V6744] := node_legacy choices phase [::] te s _ _ N6744 Logic.eq_refl.
 change (TE.vtyp (6744%num) te = Fuint 1) in T6744.
 have [T6761 V6761] := node_legacy choices phase [::] te s _ _ N6761 Logic.eq_refl.
 change (TE.vtyp (6761%num) te = Fuint 1) in T6761.
 have [T5984 V5984] := node_legacy choices phase [::] te s _ _ N5984 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5984. rewrite T5784 T5749 in T5984.
 change (TE.vtyp (5984%num) te = Fuint 1) in T5984.
 have [T6796 V6796] := node_legacy choices phase [::] te s _ _ N6796 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6796. rewrite T5784 T5749 in T6796.
 change (TE.vtyp (6796%num) te = Fuint 1) in T6796.
 have [T6727 V6727] := node_legacy choices phase [::] te s _ _ N6727 Logic.eq_refl.
 change (TE.vtyp (6727%num) te = Fuint 64) in T6727.
 have [T6729 V6729] := node_legacy choices phase [::] te s _ _ N6729 Logic.eq_refl.
 change (TE.vtyp (6729%num) te = Fuint 64) in T6729.
 have [T6731 V6731] := node_legacy choices phase [::] te s _ _ N6731 Logic.eq_refl.
 change (TE.vtyp (6731%num) te = Fuint 1) in T6731.
 have [T6775 V6775] := node_legacy choices phase [::] te s _ _ N6775 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6775. rewrite T5747 T6727 in T6775.
 change (TE.vtyp (6775%num) te = Fuint 64) in T6775.
 have [T6776 V6776] := node_legacy choices phase [::] te s _ _ N6776 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6776. rewrite T5789 T6729 in T6776.
 change (TE.vtyp (6776%num) te = Fuint 64) in T6776.
 have [T6777 V6777] := node_legacy choices phase [::] te s _ _ N6777 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6777. rewrite T6731 in T6777.
 change (TE.vtyp (6777%num) te = Fuint 1) in T6777.
 have [T6753 V6753] := node_legacy choices phase [::] te s _ _ N6753 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6753. rewrite T6775 T6727 in T6753.
 change (TE.vtyp (6753%num) te = Fuint 64) in T6753.
 have [T6754 V6754] := node_legacy choices phase [::] te s _ _ N6754 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6754. rewrite T6776 T6729 in T6754.
 change (TE.vtyp (6754%num) te = Fuint 64) in T6754.
 have [T6755 V6755] := node_legacy choices phase [::] te s _ _ N6755 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6755. rewrite T6777 T6731 in T6755.
 change (TE.vtyp (6755%num) te = Fuint 1) in T6755.
 have [T6726 V6726] := node_legacy choices phase [::] te s _ _ N6726 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6726. rewrite T6727 T6753 in T6726.
 change (TE.vtyp (6726%num) te = Fuint 64) in T6726.
 have [T6728 V6728] := node_legacy choices phase [::] te s _ _ N6728 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6728. rewrite T6729 T6754 in T6728.
 change (TE.vtyp (6728%num) te = Fuint 64) in T6728.
 have [T6730 V6730] := node_legacy choices phase [::] te s _ _ N6730 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6730. rewrite T6731 T6755 in T6730.
 change (TE.vtyp (6730%num) te = Fuint 1) in T6730.
 have [T6290 V6290] := node_legacy choices phase [::] te s _ _ N6290 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6290. rewrite T6727 T6726 in T6290.
 change (TE.vtyp (6290%num) te = Fuint 64) in T6290.
 have [T6291 V6291] := node_legacy choices phase [::] te s _ _ N6291 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6291. rewrite T6729 T6728 in T6291.
 change (TE.vtyp (6291%num) te = Fuint 64) in T6291.
 have [T6292 V6292] := node_legacy choices phase [::] te s _ _ N6292 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6292. rewrite T6731 T6730 in T6292.
 change (TE.vtyp (6292%num) te = Fuint 1) in T6292.
 have [T5977 V5977] := node_legacy choices phase [::] te s _ _ N5977 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5977. rewrite T6290 in T5977.
 change (TE.vtyp (5977%num) te = Fuint 64) in T5977.
 have [T5980 V5980] := node_legacy choices phase [::] te s _ _ N5980 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5980. rewrite T6291 in T5980.
 change (TE.vtyp (5980%num) te = Fuint 64) in T5980.
 have [T5982 V5982] := node_legacy choices phase [::] te s _ _ N5982 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5982. rewrite T6292 in T5982.
 change (TE.vtyp (5982%num) te = Fuint 1) in T5982.
 split; [exact T5984|]. split; [exact T5977|]. split; [exact T5980|]. split; [exact T5982|].
 move=> Fire State.
 have Same : Store.acc (6796%num) s = Store.acc (5984%num) s by rewrite V6796 V5984.
 rewrite value_binary in V6719. cbn [LoFirrtl.type_of_fexpr] in V6719. rewrite T6000 value_ref State in V6719.
 change (Store.acc (6719%num) s = [::false]) in V6719.
 rewrite value_binary in V6744. cbn [LoFirrtl.type_of_fexpr] in V6744. rewrite T6000 value_ref State in V6744.
 change (Store.acc (6744%num) s = [::false]) in V6744.
 rewrite value_binary in V6761. cbn [LoFirrtl.type_of_fexpr] in V6761. rewrite T6000 value_ref State in V6761.
 change (Store.acc (6761%num) s = [::true]) in V6761.
 rewrite value_mux in V6775. cbn [LoFirrtl.type_of_fexpr] in V6775. rewrite T5747 T6727 !value_ref Same Fire !zext0 in V6775.
 change (Store.acc (6775%num) s = C.fit (Fuint 64) (Store.acc (5747%num) s)) in V6775.
 rewrite value_mux in V6776. cbn [LoFirrtl.type_of_fexpr] in V6776. rewrite T5789 T6729 !value_ref Same Fire !zext0 in V6776.
 change (Store.acc (6776%num) s = C.fit (Fuint 64) (zext 32 (Store.acc (5789%num) s))) in V6776.
 rewrite fit_address in V6776; last exact Width.
 rewrite value_mux in V6777. cbn [LoFirrtl.type_of_fexpr] in V6777. rewrite T6731 !value_ref Same Fire !zext0 in V6777.
 change (Store.acc (6777%num) s = [::true]) in V6777.
 rewrite value_mux in V6753. cbn [LoFirrtl.type_of_fexpr] in V6753. rewrite T6775 T6727 !value_ref V6761 V6775 !zext0 in V6753.
 change (Store.acc (6753%num) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc (5747%num) s))) in V6753.
 rewrite fit_idempotent in V6753.
 rewrite value_mux in V6754. cbn [LoFirrtl.type_of_fexpr] in V6754. rewrite T6776 T6729 !value_ref V6761 V6776 !zext0 in V6754.
 change (Store.acc (6754%num) s = C.fit (Fuint 64) (zext 32 (Store.acc (5789%num) s))) in V6754.
 rewrite fit_address in V6754; last exact Width.
 rewrite value_mux in V6755. cbn [LoFirrtl.type_of_fexpr] in V6755. rewrite T6777 T6731 !value_ref V6761 V6777 !zext0 in V6755.
 change (Store.acc (6755%num) s = [::true]) in V6755.
 rewrite value_mux in V6726. cbn [LoFirrtl.type_of_fexpr] in V6726. rewrite T6727 T6753 !value_ref V6744 V6753 !zext0 in V6726.
 change (Store.acc (6726%num) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc (5747%num) s))) in V6726.
 rewrite fit_idempotent in V6726.
 rewrite value_mux in V6728. cbn [LoFirrtl.type_of_fexpr] in V6728. rewrite T6729 T6754 !value_ref V6744 V6754 !zext0 in V6728.
 change (Store.acc (6728%num) s = C.fit (Fuint 64) (zext 32 (Store.acc (5789%num) s))) in V6728.
 rewrite fit_address in V6728; last exact Width.
 rewrite value_mux in V6730. cbn [LoFirrtl.type_of_fexpr] in V6730. rewrite T6731 T6755 !value_ref V6744 V6755 !zext0 in V6730.
 change (Store.acc (6730%num) s = [::true]) in V6730.
 rewrite value_mux in V6290. cbn [LoFirrtl.type_of_fexpr] in V6290. rewrite T6727 T6726 !value_ref V6719 V6726 !zext0 in V6290.
 change (Store.acc (6290%num) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc (5747%num) s))) in V6290.
 rewrite fit_idempotent in V6290.
 rewrite value_mux in V6291. cbn [LoFirrtl.type_of_fexpr] in V6291. rewrite T6729 T6728 !value_ref V6719 V6728 !zext0 in V6291.
 change (Store.acc (6291%num) s = C.fit (Fuint 64) (zext 32 (Store.acc (5789%num) s))) in V6291.
 rewrite fit_address in V6291; last exact Width.
 rewrite value_mux in V6292. cbn [LoFirrtl.type_of_fexpr] in V6292. rewrite T6731 T6730 !value_ref V6719 V6730 !zext0 in V6292.
 change (Store.acc (6292%num) s = [::true]) in V6292.
 cbn [LoFirrtl.type_of_fexpr] in V5977. rewrite T6290 value_ref V6290 in V5977.
 change (Store.acc (5977%num) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc (5747%num) s))) in V5977.
 rewrite fit_idempotent in V5977.
 cbn [LoFirrtl.type_of_fexpr] in V5980. rewrite T6291 value_ref V6291 in V5980.
 change (Store.acc (5980%num) s = C.fit (Fuint 64) (zext 32 (Store.acc (5789%num) s))) in V5980.
 rewrite fit_address in V5980; last exact Width.
 cbn [LoFirrtl.type_of_fexpr] in V5982. rewrite T6292 value_ref V6292 in V5982.
 change (Store.acc (5982%num) s = [::true]) in V5982.
 split; [exact V5977|]. split; [exact V5980|exact V5982].
Qed.
End ProtocolIRead.
