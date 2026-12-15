From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module ProtocolDRead.
Lemma fit_address a : size a = 32 -> C.fit (Fuint 64) (zext 32 a) = zext 32 a.
Proof. intro W. apply fit_at_width. rewrite size_zext W. reflexivity. Qed.
Lemma capture choices phase te s :
TE.vtyp (4298%num) te = Fuint 3 ->
TE.vtyp (3605%num) te = Fuint 64 ->
TE.vtyp (3649%num) te = Fuint 32 ->
TE.vtyp (3644%num) te = Fuint 1 ->
TE.vtyp (3607%num) te = Fuint 1 ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5017%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (4298%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5042%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (4298%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5059%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (4298%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4282%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5093%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5025%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5027%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5029%num)
  (@Econst VarOrder.T (Fuint 1) [:: false]) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5072%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (3605%num)) (@Eref VarOrder.T (5025%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5073%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (3649%num)) (@Eref VarOrder.T (5027%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5074%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (5029%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5051%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5072%num)) (@Eref VarOrder.T (5025%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5052%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5073%num)) (@Eref VarOrder.T (5027%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5053%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5074%num)) (@Eref VarOrder.T (5029%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5024%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5025%num)) (@Eref VarOrder.T (5051%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5026%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5027%num)) (@Eref VarOrder.T (5052%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5028%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5029%num)) (@Eref VarOrder.T (5053%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4589%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5025%num)) (@Eref VarOrder.T (5024%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4590%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5027%num)) (@Eref VarOrder.T (5026%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4591%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5029%num)) (@Eref VarOrder.T (5028%num))) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4275%num)
  (@Eref VarOrder.T (4589%num)) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4278%num)
  (@Eref VarOrder.T (4590%num)) ->
LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4280%num)
  (@Eref VarOrder.T (4591%num)) ->
 size (Store.acc (3649%num) s) = 32 ->
 TE.vtyp (4282%num) te = Fuint 1 /\
 TE.vtyp (4275%num) te = Fuint 64 /\ TE.vtyp (4278%num) te = Fuint 64 /\ TE.vtyp (4280%num) te = Fuint 1 /\
 (is_zero (Store.acc (4282%num) s) = false ->
 Store.acc (4298%num) s = [::false;true;false] ->
 Store.acc (4275%num) s = C.fit (Fuint 64) (Store.acc (3605%num) s) /\
 Store.acc (4278%num) s = zext 32 (Store.acc (3649%num) s) /\
 Store.acc (4280%num) s = [::true]).
Proof.
 move=> T4298 T3605 T3649 T3644 T3607
 N5017 N5042 N5059 N4282 N5093 N5025 N5027 N5029 N5072 N5073 N5074 N5051 N5052 N5053 N5024 N5026 N5028 N4589 N4590 N4591 N4275 N4278 N4280 Width.
 have [T5017 V5017] := node_legacy choices phase [::] te s _ _ N5017 Logic.eq_refl.
 change (TE.vtyp (5017%num) te = Fuint 1) in T5017.
 have [T5042 V5042] := node_legacy choices phase [::] te s _ _ N5042 Logic.eq_refl.
 change (TE.vtyp (5042%num) te = Fuint 1) in T5042.
 have [T5059 V5059] := node_legacy choices phase [::] te s _ _ N5059 Logic.eq_refl.
 change (TE.vtyp (5059%num) te = Fuint 1) in T5059.
 have [T4282 V4282] := node_legacy choices phase [::] te s _ _ N4282 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T4282. rewrite T3644 T3607 in T4282.
 change (TE.vtyp (4282%num) te = Fuint 1) in T4282.
 have [T5093 V5093] := node_legacy choices phase [::] te s _ _ N5093 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5093. rewrite T3644 T3607 in T5093.
 change (TE.vtyp (5093%num) te = Fuint 1) in T5093.
 have [T5025 V5025] := node_legacy choices phase [::] te s _ _ N5025 Logic.eq_refl.
 change (TE.vtyp (5025%num) te = Fuint 64) in T5025.
 have [T5027 V5027] := node_legacy choices phase [::] te s _ _ N5027 Logic.eq_refl.
 change (TE.vtyp (5027%num) te = Fuint 64) in T5027.
 have [T5029 V5029] := node_legacy choices phase [::] te s _ _ N5029 Logic.eq_refl.
 change (TE.vtyp (5029%num) te = Fuint 1) in T5029.
 have [T5072 V5072] := node_legacy choices phase [::] te s _ _ N5072 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5072. rewrite T3605 T5025 in T5072.
 change (TE.vtyp (5072%num) te = Fuint 64) in T5072.
 have [T5073 V5073] := node_legacy choices phase [::] te s _ _ N5073 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5073. rewrite T3649 T5027 in T5073.
 change (TE.vtyp (5073%num) te = Fuint 64) in T5073.
 have [T5074 V5074] := node_legacy choices phase [::] te s _ _ N5074 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5074. rewrite T5029 in T5074.
 change (TE.vtyp (5074%num) te = Fuint 1) in T5074.
 have [T5051 V5051] := node_legacy choices phase [::] te s _ _ N5051 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5051. rewrite T5072 T5025 in T5051.
 change (TE.vtyp (5051%num) te = Fuint 64) in T5051.
 have [T5052 V5052] := node_legacy choices phase [::] te s _ _ N5052 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5052. rewrite T5073 T5027 in T5052.
 change (TE.vtyp (5052%num) te = Fuint 64) in T5052.
 have [T5053 V5053] := node_legacy choices phase [::] te s _ _ N5053 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5053. rewrite T5074 T5029 in T5053.
 change (TE.vtyp (5053%num) te = Fuint 1) in T5053.
 have [T5024 V5024] := node_legacy choices phase [::] te s _ _ N5024 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5024. rewrite T5025 T5051 in T5024.
 change (TE.vtyp (5024%num) te = Fuint 64) in T5024.
 have [T5026 V5026] := node_legacy choices phase [::] te s _ _ N5026 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5026. rewrite T5027 T5052 in T5026.
 change (TE.vtyp (5026%num) te = Fuint 64) in T5026.
 have [T5028 V5028] := node_legacy choices phase [::] te s _ _ N5028 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T5028. rewrite T5029 T5053 in T5028.
 change (TE.vtyp (5028%num) te = Fuint 1) in T5028.
 have [T4589 V4589] := node_legacy choices phase [::] te s _ _ N4589 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T4589. rewrite T5025 T5024 in T4589.
 change (TE.vtyp (4589%num) te = Fuint 64) in T4589.
 have [T4590 V4590] := node_legacy choices phase [::] te s _ _ N4590 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T4590. rewrite T5027 T5026 in T4590.
 change (TE.vtyp (4590%num) te = Fuint 64) in T4590.
 have [T4591 V4591] := node_legacy choices phase [::] te s _ _ N4591 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T4591. rewrite T5029 T5028 in T4591.
 change (TE.vtyp (4591%num) te = Fuint 1) in T4591.
 have [T4275 V4275] := node_legacy choices phase [::] te s _ _ N4275 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T4275. rewrite T4589 in T4275.
 change (TE.vtyp (4275%num) te = Fuint 64) in T4275.
 have [T4278 V4278] := node_legacy choices phase [::] te s _ _ N4278 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T4278. rewrite T4590 in T4278.
 change (TE.vtyp (4278%num) te = Fuint 64) in T4278.
 have [T4280 V4280] := node_legacy choices phase [::] te s _ _ N4280 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T4280. rewrite T4591 in T4280.
 change (TE.vtyp (4280%num) te = Fuint 1) in T4280.
 split; [exact T4282|]. split; [exact T4275|]. split; [exact T4278|]. split; [exact T4280|].
 move=> Fire State.
 have Same : Store.acc (5093%num) s = Store.acc (4282%num) s by rewrite V5093 V4282.
 rewrite value_binary in V5017. cbn [LoFirrtl.type_of_fexpr] in V5017. rewrite T4298 value_ref State in V5017.
 change (Store.acc (5017%num) s = [::false]) in V5017.
 rewrite value_binary in V5042. cbn [LoFirrtl.type_of_fexpr] in V5042. rewrite T4298 value_ref State in V5042.
 change (Store.acc (5042%num) s = [::false]) in V5042.
 rewrite value_binary in V5059. cbn [LoFirrtl.type_of_fexpr] in V5059. rewrite T4298 value_ref State in V5059.
 change (Store.acc (5059%num) s = [::true]) in V5059.
 rewrite value_mux in V5072. cbn [LoFirrtl.type_of_fexpr] in V5072. rewrite T3605 T5025 !value_ref Same Fire !zext0 in V5072.
 change (Store.acc (5072%num) s = C.fit (Fuint 64) (Store.acc (3605%num) s)) in V5072.
 rewrite value_mux in V5073. cbn [LoFirrtl.type_of_fexpr] in V5073. rewrite T3649 T5027 !value_ref Same Fire !zext0 in V5073.
 change (Store.acc (5073%num) s = C.fit (Fuint 64) (zext 32 (Store.acc (3649%num) s))) in V5073.
 rewrite fit_address in V5073; last exact Width.
 rewrite value_mux in V5074. cbn [LoFirrtl.type_of_fexpr] in V5074. rewrite T5029 !value_ref Same Fire !zext0 in V5074.
 change (Store.acc (5074%num) s = [::true]) in V5074.
 rewrite value_mux in V5051. cbn [LoFirrtl.type_of_fexpr] in V5051. rewrite T5072 T5025 !value_ref V5059 V5072 !zext0 in V5051.
 change (Store.acc (5051%num) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc (3605%num) s))) in V5051.
 rewrite fit_idempotent in V5051.
 rewrite value_mux in V5052. cbn [LoFirrtl.type_of_fexpr] in V5052. rewrite T5073 T5027 !value_ref V5059 V5073 !zext0 in V5052.
 change (Store.acc (5052%num) s = C.fit (Fuint 64) (zext 32 (Store.acc (3649%num) s))) in V5052.
 rewrite fit_address in V5052; last exact Width.
 rewrite value_mux in V5053. cbn [LoFirrtl.type_of_fexpr] in V5053. rewrite T5074 T5029 !value_ref V5059 V5074 !zext0 in V5053.
 change (Store.acc (5053%num) s = [::true]) in V5053.
 rewrite value_mux in V5024. cbn [LoFirrtl.type_of_fexpr] in V5024. rewrite T5025 T5051 !value_ref V5042 V5051 !zext0 in V5024.
 change (Store.acc (5024%num) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc (3605%num) s))) in V5024.
 rewrite fit_idempotent in V5024.
 rewrite value_mux in V5026. cbn [LoFirrtl.type_of_fexpr] in V5026. rewrite T5027 T5052 !value_ref V5042 V5052 !zext0 in V5026.
 change (Store.acc (5026%num) s = C.fit (Fuint 64) (zext 32 (Store.acc (3649%num) s))) in V5026.
 rewrite fit_address in V5026; last exact Width.
 rewrite value_mux in V5028. cbn [LoFirrtl.type_of_fexpr] in V5028. rewrite T5029 T5053 !value_ref V5042 V5053 !zext0 in V5028.
 change (Store.acc (5028%num) s = [::true]) in V5028.
 rewrite value_mux in V4589. cbn [LoFirrtl.type_of_fexpr] in V4589. rewrite T5025 T5024 !value_ref V5017 V5024 !zext0 in V4589.
 change (Store.acc (4589%num) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc (3605%num) s))) in V4589.
 rewrite fit_idempotent in V4589.
 rewrite value_mux in V4590. cbn [LoFirrtl.type_of_fexpr] in V4590. rewrite T5027 T5026 !value_ref V5017 V5026 !zext0 in V4590.
 change (Store.acc (4590%num) s = C.fit (Fuint 64) (zext 32 (Store.acc (3649%num) s))) in V4590.
 rewrite fit_address in V4590; last exact Width.
 rewrite value_mux in V4591. cbn [LoFirrtl.type_of_fexpr] in V4591. rewrite T5029 T5028 !value_ref V5017 V5028 !zext0 in V4591.
 change (Store.acc (4591%num) s = [::true]) in V4591.
 cbn [LoFirrtl.type_of_fexpr] in V4275. rewrite T4589 value_ref V4589 in V4275.
 change (Store.acc (4275%num) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc (3605%num) s))) in V4275.
 rewrite fit_idempotent in V4275.
 cbn [LoFirrtl.type_of_fexpr] in V4278. rewrite T4590 value_ref V4590 in V4278.
 change (Store.acc (4278%num) s = C.fit (Fuint 64) (zext 32 (Store.acc (3649%num) s))) in V4278.
 rewrite fit_address in V4278; last exact Width.
 cbn [LoFirrtl.type_of_fexpr] in V4280. rewrite T4591 value_ref V4591 in V4280.
 change (Store.acc (4280%num) s = [::true]) in V4280.
 split; [exact V4275|]. split; [exact V4278|exact V4280].
Qed.
End ProtocolDRead.
