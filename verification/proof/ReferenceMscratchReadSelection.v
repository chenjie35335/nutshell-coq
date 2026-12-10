From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchReadHelpers ReferenceMscratchReadGuards ReferenceMscratchReadOutput32 ReferenceMscratchReadOutput64.
Module ReferenceMscratchReadSelection.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module H:=ReferenceMscratchReadHelpers.ReferenceMscratchReadHelpers.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env Store.acc TE.vtyp.
(* Each actual-node equation is checked in its own small proof context.
   The only semantic premise is the original address832 selection. *)
Lemma value_21960 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 832 ->
 Store.acc (21960%num)(C.current_values(V.view_state view))=
 (if (Store.acc (14551%num) (C.current_values(V.view_state view)))==from_nat 8 64 then Store.acc (14660%num) (C.current_values(V.view_state view)) else zeros 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21960:=H.node_at view 285 (21960%num) _ Logic.eq_refl.
 have N21963:=H.node_at view 284 (21963%num) _ Logic.eq_refl.
 have T21963:=H.typed64_at view 141 (21963%num) Logic.eq_refl.
 have W21963:=@H.node_width choices phase [::] te store (21963%num) _ 64 N21963 T21963.
 have E21964:=ReferenceMscratchReadGuards.ReferenceMscratchReadGuards.value_21964 view Address.
 have E21963:=ReferenceMscratchReadOutput64.ReferenceMscratchReadOutput64.value_21963 view Address.
 have [Q21960 E21960]:=P.node_legacy choices phase [::] te store (21960%num) _ N21960 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21960.
 cbn [L.type_of_fexpr] in E21960.
 rewrite T21963 in E21960.
 rewrite !zext0 E21964 H.zero_singleton negbK in E21960.
 change (Store.acc (21960%num) store=C.fit (Fuint 64) (if (Store.acc (14551%num) store)==from_nat 8 64 then Store.acc (21963%num) store else (zeros 64))) in E21960.
 rewrite (H.fit_choice64 _ _ _ W21963 (size_zeros 64)) E21963 in E21960.
 exact E21960.
Qed.
Lemma value_21959 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 832 ->
 Store.acc (21959%num)(C.current_values(V.view_state view))=
 (if (Store.acc (14551%num) (C.current_values(V.view_state view)))==from_nat 8 32 then zext 32 (low 32 (Store.acc (14660%num) (C.current_values(V.view_state view)))) else if (Store.acc (14551%num) (C.current_values(V.view_state view)))==from_nat 8 64 then Store.acc (14660%num) (C.current_values(V.view_state view)) else zeros 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21959:=H.node_at view 286 (21959%num) _ Logic.eq_refl.
 have N21960:=H.node_at view 285 (21960%num) _ Logic.eq_refl.
 have N21961:=H.node_at view 273 (21961%num) _ Logic.eq_refl.
 have T21960:=H.typed64_at view 142 (21960%num) Logic.eq_refl.
 have T21961:=H.typed64_at view 133 (21961%num) Logic.eq_refl.
 have W21960:=@H.node_width choices phase [::] te store (21960%num) _ 64 N21960 T21960.
 have W21961:=@H.node_width choices phase [::] te store (21961%num) _ 64 N21961 T21961.
 have E21962:=ReferenceMscratchReadGuards.ReferenceMscratchReadGuards.value_21962 view Address.
 have E21961:=ReferenceMscratchReadOutput32.ReferenceMscratchReadOutput32.value_21961 view Address.
 have E21960:=value_21960 view Address.
 have [Q21959 E21959]:=P.node_legacy choices phase [::] te store (21959%num) _ N21959 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21959.
 cbn [L.type_of_fexpr] in E21959.
 rewrite T21961 T21960 in E21959.
 rewrite !zext0 E21962 H.zero_singleton negbK in E21959.
 change (Store.acc (21959%num) store=C.fit (Fuint 64) (if (Store.acc (14551%num) store)==from_nat 8 32 then Store.acc (21961%num) store else (Store.acc (21960%num) store))) in E21959.
 rewrite (H.fit_choice64 _ _ _ W21961 W21960) E21961 E21960 in E21959.
 exact E21959.
Qed.
Lemma value_21958 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 832 ->
 Store.acc (21958%num)(C.current_values(V.view_state view))=
 (if (Store.acc (14551%num) (C.current_values(V.view_state view)))==from_nat 8 32 then zext 32 (low 32 (Store.acc (14660%num) (C.current_values(V.view_state view)))) else if (Store.acc (14551%num) (C.current_values(V.view_state view)))==from_nat 8 64 then Store.acc (14660%num) (C.current_values(V.view_state view)) else zeros 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21958:=H.node_at view 287 (21958%num) _ Logic.eq_refl.
 have N21959:=H.node_at view 286 (21959%num) _ Logic.eq_refl.
 have T21959:=H.typed64_at view 143 (21959%num) Logic.eq_refl.
 have W21959:=@H.node_width choices phase [::] te store (21959%num) _ 64 N21959 T21959.
 have E21959:=value_21959 view Address.
 have [Q21958 E21958]:=P.node_legacy choices phase [::] te store (21958%num) _ N21958 Logic.eq_refl.
 cbn [L.type_of_fexpr] in E21958. rewrite T21959 P.value_ref (P.fit_at_width _ _ W21959) E21959 in E21958.
 exact E21958.
Qed.
Lemma value_21956 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 832 ->
 Store.acc (21956%num)(C.current_values(V.view_state view))=
 (if (Store.acc (14551%num) (C.current_values(V.view_state view)))==from_nat 8 32 then zext 32 (low 32 (Store.acc (14660%num) (C.current_values(V.view_state view)))) else if (Store.acc (14551%num) (C.current_values(V.view_state view)))==from_nat 8 64 then Store.acc (14660%num) (C.current_values(V.view_state view)) else zeros 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21956:=H.node_at view 288 (21956%num) _ Logic.eq_refl.
 have N21958:=H.node_at view 287 (21958%num) _ Logic.eq_refl.
 have T21958:=H.typed64_at view 144 (21958%num) Logic.eq_refl.
 have W21958:=@H.node_width choices phase [::] te store (21958%num) _ 64 N21958 T21958.
 have E21958:=value_21958 view Address.
 have [Q21956 E21956]:=P.node_legacy choices phase [::] te store (21956%num) _ N21956 Logic.eq_refl.
 change (Store.acc (21956%num) store=C.fit (Fuint 64) (extract 63 0 (Store.acc (21958%num) store))) in E21956.
 rewrite (P.fit_at_width _ _ (size_extract 63 0 _)) H.extract63_0 in E21956.
 have Low21956:low 64 (Store.acc (21958%num) store)=Store.acc (21958%num) store by rewrite -W21958 low_size.
 rewrite Low21956 E21958 in E21956.
 exact E21956.
Qed.
Print Assumptions value_21956.
End ReferenceMscratchReadSelection.
