From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchReadHelpers ReferenceMscratchReadData64.
Module ReferenceMscratchReadData32.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module H:=ReferenceMscratchReadHelpers.ReferenceMscratchReadHelpers.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env Store.acc TE.vtyp.
(* Each actual-node equation is checked in its own small proof context.
   The only semantic premise is the original address832 selection. *)
Lemma value_21984 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 832 ->
 Store.acc (21984%num)(C.current_values(V.view_state view))=
 low 32 (Store.acc (14660%num) (C.current_values(V.view_state view))).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21984:=H.node_at view 175 (21984%num) _ Logic.eq_refl.
 have E21974:=ReferenceMscratchReadData64.ReferenceMscratchReadData64.value_21974 view Address.
 have [Q21984 E21984]:=P.node_legacy choices phase [::] te store (21984%num) _ N21984 Logic.eq_refl.
 change (Store.acc (21984%num) store=C.fit (Fuint 32) (extract 31 0 (Store.acc (21974%num) store))) in E21984.
 rewrite (P.fit_at_width _ _ (size_extract 31 0 _)) H.extract31_0 in E21984.
 rewrite E21974 in E21984.
 exact E21984.
Qed.
Print Assumptions value_21984.
End ReferenceMscratchReadData32.
