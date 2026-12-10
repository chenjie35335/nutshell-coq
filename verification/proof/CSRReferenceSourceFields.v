From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ReferenceMscratchCSRRWIZimmBindings CSRReferenceSourceIndexBindings CSRReferenceSourceIndexMath ParameterizedRFTransitionCone.
Module CSRReferenceSourceFields.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Theorem actual_source_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view) in
 Store.acc 40184%num store=extract 19 15 (Store.acc 14936%num store) /\
 Store.acc 40186%num store=extract 19 15 (Store.acc 14936%num store) /\
 Store.acc 40188%num store=extract 19 15 (Store.acc 14936%num store) /\
 Store.acc 40190%num store=extract 19 15 (Store.acc 14936%num store) /\
 Store.acc 40192%num store=extract 19 15 (Store.acc 14936%num store) /\
 Store.acc 40194%num store=extract 19 15 (Store.acc 14936%num store) /\
 Store.acc 40196%num store=extract 19 15 (Store.acc 14936%num store).
Proof.
 move=> store.
 have Width:size(extract 19 15 (Store.acc 14936%num store))=5 by exact (size_extract 19 15 _).
 have N34913:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (34913%num) _ ltac:(apply CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.pending;unfold CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.statements;do 0 right;left;reflexivity).
 have [_ E34913]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (34913%num) _ N34913 Logic.eq_refl.
 change (Store.acc (34913%num) store=LoCircuit.LoCircuit.fit (Fuint 20) (extract 19 0 (Store.acc (14936%num) store))) in E34913.
 have N40184:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40184%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 5 right;left;reflexivity).
 have [_ E40184]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (40184%num) _ N40184 Logic.eq_refl.
 change (Store.acc (40184%num) store=LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (Store.acc (34913%num) store))) in E40184.
 rewrite E34913 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.nested_source_field in E40184.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ Width) in E40184.
 have N34912:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (34912%num) _ ltac:(apply CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.pending;unfold CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.statements;do 1 right;left;reflexivity).
 have [_ E34912]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (34912%num) _ N34912 Logic.eq_refl.
 change (Store.acc (34912%num) store=LoCircuit.LoCircuit.fit (Fuint 20) (extract 19 0 (Store.acc (14936%num) store))) in E34912.
 have N40186:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40186%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 8 right;left;reflexivity).
 have [_ E40186]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (40186%num) _ N40186 Logic.eq_refl.
 change (Store.acc (40186%num) store=LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (Store.acc (34912%num) store))) in E40186.
 rewrite E34912 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.nested_source_field in E40186.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ Width) in E40186.
 have N34911:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (34911%num) _ ltac:(apply CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.pending;unfold CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.statements;do 2 right;left;reflexivity).
 have [_ E34911]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (34911%num) _ N34911 Logic.eq_refl.
 change (Store.acc (34911%num) store=LoCircuit.LoCircuit.fit (Fuint 20) (extract 19 0 (Store.acc (14936%num) store))) in E34911.
 have N40188:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40188%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 11 right;left;reflexivity).
 have [_ E40188]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (40188%num) _ N40188 Logic.eq_refl.
 change (Store.acc (40188%num) store=LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (Store.acc (34911%num) store))) in E40188.
 rewrite E34911 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.nested_source_field in E40188.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ Width) in E40188.
 have N34910:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (34910%num) _ ltac:(apply CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.pending;unfold CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.statements;do 3 right;left;reflexivity).
 have [_ E34910]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (34910%num) _ N34910 Logic.eq_refl.
 change (Store.acc (34910%num) store=LoCircuit.LoCircuit.fit (Fuint 20) (extract 19 0 (Store.acc (14936%num) store))) in E34910.
 have N40190:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40190%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 15 right;left;reflexivity).
 have [_ E40190]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (40190%num) _ N40190 Logic.eq_refl.
 change (Store.acc (40190%num) store=LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (Store.acc (34910%num) store))) in E40190.
 rewrite E34910 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.nested_source_field in E40190.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ Width) in E40190.
 have N34909:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (34909%num) _ ltac:(apply CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.pending;unfold CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.statements;do 4 right;left;reflexivity).
 have [_ E34909]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (34909%num) _ N34909 Logic.eq_refl.
 change (Store.acc (34909%num) store=LoCircuit.LoCircuit.fit (Fuint 20) (extract 19 0 (Store.acc (14936%num) store))) in E34909.
 have N40192:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40192%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 16 right;left;reflexivity).
 have [_ E40192]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (40192%num) _ N40192 Logic.eq_refl.
 change (Store.acc (40192%num) store=LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (Store.acc (34909%num) store))) in E40192.
 rewrite E34909 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.nested_source_field in E40192.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ Width) in E40192.
 have N34908:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (34908%num) _ ltac:(apply CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.pending;unfold CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.statements;do 5 right;left;reflexivity).
 have [_ E34908]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (34908%num) _ N34908 Logic.eq_refl.
 change (Store.acc (34908%num) store=LoCircuit.LoCircuit.fit (Fuint 20) (extract 19 0 (Store.acc (14936%num) store))) in E34908.
 have N40194:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40194%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 17 right;left;reflexivity).
 have [_ E40194]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (40194%num) _ N40194 Logic.eq_refl.
 change (Store.acc (40194%num) store=LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (Store.acc (34908%num) store))) in E40194.
 rewrite E34908 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.nested_source_field in E40194.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ Width) in E40194.
 have N34907:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (34907%num) _ ltac:(apply CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.pending;unfold CSRReferenceSourceIndexBindings.CSRReferenceSourceIndexBindings.statements;do 6 right;left;reflexivity).
 have [_ E34907]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (34907%num) _ N34907 Logic.eq_refl.
 change (Store.acc (34907%num) store=LoCircuit.LoCircuit.fit (Fuint 20) (extract 19 0 (Store.acc (14936%num) store))) in E34907.
 have N40196:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40196%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 18 right;left;reflexivity).
 have [_ E40196]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (40196%num) _ N40196 Logic.eq_refl.
 change (Store.acc (40196%num) store=LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (Store.acc (34907%num) store))) in E40196.
 rewrite E34907 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.nested_source_field in E40196.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ Width) in E40196.
 repeat split; assumption.
Qed.
Print Assumptions actual_source_fields.
End CSRReferenceSourceFields.
