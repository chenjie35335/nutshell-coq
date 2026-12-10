From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MscratchWDataBindings MscratchDataTypes ParameterizedRFTransitionCone LoExpressionFacts.
Module MscratchWDataImmediate.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module D:=MscratchDataTypes.MscratchDataTypes.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem actual_zimm {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (44069%num) (C.current_values (V.view_state view))=
 zext 59 (extract 19 15 (Store.acc (41537%num) (C.current_values (V.view_state view)))).
Proof.
 have N44263:=V.view_nodes view (44263%num) _ ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending;unfold MscratchWDataBindings.MscratchWDataBindings.statements;left;reflexivity).
 have [_ E44263]:=P.node_legacy choices phase [::] _ _ (44263%num) _ N44263 Logic.eq_refl.
 change (Store.acc (44263%num) (C.current_values (V.view_state view))=C.fit (Fuint 5) (extract 19 15 (Store.acc (41537%num) (C.current_values (V.view_state view))))) in E44263.
 rewrite P.fit_at_width in E44263; last exact (size_extract 19 15 _).
 have N44069:=V.view_nodes view (44069%num) _ ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending;unfold MscratchWDataBindings.MscratchWDataBindings.statements;right;left;reflexivity).
 have [_ E44069]:=P.node_legacy choices phase [::] _ _ (44069%num) _ N44069 Logic.eq_refl.
 have Typ:=D.field_type view (44263%num) (Fuint 5) ltac:(unfold D.fields;do 4 right;left;reflexivity).
 cbn [LoFirrtl.type_of_fexpr] in E44069. rewrite Typ in E44069.
 rewrite LoExpressionFacts.value_binary in E44069. cbn [LoFirrtl.type_of_fexpr] in E44069. rewrite Typ in E44069.
 change (Store.acc (44069%num) (C.current_values (V.view_state view))=C.fit (Fuint 64) (zext 59 (Store.acc (44263%num) (C.current_values (V.view_state view))))) in E44069.
 rewrite E44263 P.fit_at_width in E44069; first exact E44069.
 by rewrite size_zext size_extract.
Qed.
Print Assumptions actual_zimm.
End MscratchWDataImmediate.
