From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ParameterizedRFTransitionCone ReferenceMemoryForwardValidPartnerBindings.
Module ReferenceMemoryForwardValidPartnerFields.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids.
Section Edge.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Let te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
Lemma field_40692 : Store.acc (40692%num) store=extract 11 7(Store.acc 14936%num store).
Proof.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40692%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidPartnerBindings.ReferenceMemoryForwardValidPartnerBindings.pending;unfold NutProof.ReferenceMemoryForwardValidPartnerBindings.ReferenceMemoryForwardValidPartnerBindings.statements;do 0 right;left;reflexivity).
 have [_ Equation]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40692%num) _ Node Logic.eq_refl.
 change (Store.acc (40692%num) store=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7(Store.acc 14936%num store))) in Equation.
 have Width:size(extract 11 7(Store.acc 14936%num store))=5 by rewrite size_extract.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 (extract 11 7(Store.acc 14936%num store)) Width) in Equation.
 exact Equation.
Qed.
Lemma field_41051 : Store.acc (41051%num) store=extract 11 7(Store.acc 14936%num store).
Proof.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41051%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidPartnerBindings.ReferenceMemoryForwardValidPartnerBindings.pending;unfold NutProof.ReferenceMemoryForwardValidPartnerBindings.ReferenceMemoryForwardValidPartnerBindings.statements;do 1 right;left;reflexivity).
 have [_ Equation]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (41051%num) _ Node Logic.eq_refl.
 change (Store.acc (41051%num) store=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7(Store.acc 14936%num store))) in Equation.
 have Width:size(extract 11 7(Store.acc 14936%num store))=5 by rewrite size_extract.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 (extract 11 7(Store.acc 14936%num store)) Width) in Equation.
 exact Equation.
Qed.
End Edge.
Print Assumptions field_40692.
Print Assumptions field_41051.
End ReferenceMemoryForwardValidPartnerFields.
