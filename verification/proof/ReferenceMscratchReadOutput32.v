From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchReadHelpers ReferenceMscratchReadGuards ReferenceMscratchReadAddressMask ReferenceMscratchReadMask64 ReferenceMscratchReadData32.
Module ReferenceMscratchReadOutput32.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module H:=ReferenceMscratchReadHelpers.ReferenceMscratchReadHelpers.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env Store.acc TE.vtyp.
(* Each actual-node equation is checked in its own small proof context.
   The only semantic premise is the original address832 selection. *)
Lemma value_21983 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 832 ->
 Store.acc (21983%num)(C.current_values(V.view_state view))=
 zext 32 (low 32 (Store.acc (14660%num) (C.current_values(V.view_state view)))).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21983:=H.node_at view 270 (21983%num) _ Logic.eq_refl.
 have T21972:=H.typed64_at view 129 (21972%num) Logic.eq_refl.
 have T21984:=H.typed32_at view 3 (21984%num) Logic.eq_refl.
 have E21984:=ReferenceMscratchReadData32.ReferenceMscratchReadData32.value_21984 view Address.
 have E21972:=ReferenceMscratchReadMask64.ReferenceMscratchReadMask64.value_21972 view Address.
 have [Q21983 E21983]:=P.node_legacy choices phase [::] te store (21983%num) _ N21983 Logic.eq_refl.
 cbn [L.type_of_fexpr] in E21983. rewrite T21984 T21972 in E21983.
 rewrite (H.and_value32_64 _ _ _ _ T21984 T21972) E21984 E21972 in E21983.
 have ExtWidth21983:size (zext 32 (low 32 (Store.acc (14660%num) store)))=64 by rewrite size_zext size_low.
 have Mask21983:=andB1 (zext 32 (low 32 (Store.acc (14660%num) store))). rewrite ExtWidth21983 in Mask21983.
 rewrite Mask21983 (P.fit_at_width _ _ ExtWidth21983) in E21983.
 exact E21983.
Qed.
Lemma value_21978 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 832 ->
 Store.acc (21978%num)(C.current_values(V.view_state view))=
 zext 32 (low 32 (Store.acc (14660%num) (C.current_values(V.view_state view)))).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21978:=H.node_at view 271 (21978%num) _ Logic.eq_refl.
 have N21983:=H.node_at view 270 (21983%num) _ Logic.eq_refl.
 have T21983:=H.typed64_at view 130 (21983%num) Logic.eq_refl.
 have W21983:=@H.node_width choices phase [::] te store (21983%num) _ 64 N21983 T21983.
 have E21971:=ReferenceMscratchReadAddressMask.ReferenceMscratchReadAddressMask.value_21971 view Address.
 have E21983:=value_21983 view Address.
 have [Q21978 E21978]:=P.node_legacy choices phase [::] te store (21978%num) _ N21978 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21978.
 cbn [L.type_of_fexpr] in E21978.
 rewrite T21983 in E21978.
 rewrite !zext0 E21971 H.zero_singleton negbK in E21978.
 change (Store.acc (21978%num) store=C.fit (Fuint 64) (Store.acc (21983%num) store)) in E21978.
 rewrite (P.fit_at_width _ _ W21983) E21983 in E21978.
 exact E21978.
Qed.
Lemma value_21961 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 832 ->
 Store.acc (21961%num)(C.current_values(V.view_state view))=
 zext 32 (low 32 (Store.acc (14660%num) (C.current_values(V.view_state view)))).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21961:=H.node_at view 273 (21961%num) _ Logic.eq_refl.
 have N21978:=H.node_at view 271 (21978%num) _ Logic.eq_refl.
 have T21978:=H.typed64_at view 131 (21978%num) Logic.eq_refl.
 have T21979:=H.typed64_at view 132 (21979%num) Logic.eq_refl.
 have W21978:=@H.node_width choices phase [::] te store (21978%num) _ 64 N21978 T21978.
 have E21980:=ReferenceMscratchReadGuards.ReferenceMscratchReadGuards.value_21980 view Address.
 have E21978:=value_21978 view Address.
 have [Q21961 E21961]:=P.node_legacy choices phase [::] te store (21961%num) _ N21961 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21961.
 cbn [L.type_of_fexpr] in E21961.
 rewrite T21979 T21978 in E21961.
 rewrite !zext0 E21980 H.zero_singleton negbK in E21961.
 change (Store.acc (21961%num) store=C.fit (Fuint 64) (Store.acc (21978%num) store)) in E21961.
 rewrite (P.fit_at_width _ _ W21978) E21978 in E21961.
 exact E21961.
Qed.
Print Assumptions value_21961.
End ReferenceMscratchReadOutput32.
