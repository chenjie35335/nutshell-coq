From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryInstructionBindings ParameterizedRFTransitionCone ScalarNodeProjection ActualRegisterLane.
Module ReferenceMemoryInstructionView.



Local Opaque LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma instruction_types : TE.vtyp 9773%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32 /\
 TE.vtyp 41232%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32 /\
 TE.vtyp 41231%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32 /\
 TE.vtyp 14936%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 have Input:=NutProof.ReferenceMemoryInstructionBindings.ReferenceMemoryInstructionBindings.wire_type choices phase previous inputs states view 9773%num 32 (or_introl Logic.eq_refl).
 have T0:=proj1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.ReferenceMemoryInstructionBindings.ReferenceMemoryInstructionBindings.statement_by_index 0 Logic.eq_refl)).
 cbn [LoFirrtl.type_of_fexpr] in T0. rewrite Input in T0.
 change (TE.vtyp 41232%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32) in T0.
 have T1:=proj1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.ReferenceMemoryInstructionBindings.ReferenceMemoryInstructionBindings.statement_by_index 1 Logic.eq_refl)).
 cbn [LoFirrtl.type_of_fexpr] in T1. rewrite T0 in T1.
 change (TE.vtyp 41231%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32) in T1.
 have T2:=proj1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.ReferenceMemoryInstructionBindings.ReferenceMemoryInstructionBindings.statement_by_index 2 Logic.eq_refl)).
 cbn [LoFirrtl.type_of_fexpr] in T2. rewrite T1 in T2.
 exact(conj Input (conj T0 (conj T1 T2))).
Qed.
Theorem instruction_type : TE.vtyp 14936%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof. exact(proj2(proj2(proj2 instruction_types))). Qed.
Theorem instruction_shape : Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 32 0 else
 if is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 32 19 else
 low 32(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have [Input [T0 [T1 T2]]]:=instruction_types.
 have [_ V0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.ReferenceMemoryInstructionBindings.ReferenceMemoryInstructionBindings.statement_by_index 0 Logic.eq_refl)) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V0.
 cbn [LoFirrtl.type_of_fexpr] in V0.
 rewrite Input !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V0.
 rewrite ?subnn ?zext0 in V0.
 have M0:Store.acc 41232%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 32 19 else low 32(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { case Guard:(is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) in V0 |- *.
   - change (Store.acc 41232%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 32 19) in V0. exact V0.
   - rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in V0.
     change (Store.acc 41232%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) in V0. exact V0. }
 have S0:size(Store.acc 41232%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32.
 { rewrite M0. case:(is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));[reflexivity|by rewrite size_low]. }
 have [_ V1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.ReferenceMemoryInstructionBindings.ReferenceMemoryInstructionBindings.statement_by_index 1 Logic.eq_refl)) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V1.
 cbn [LoFirrtl.type_of_fexpr] in V1.
 rewrite T0 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V1.
 rewrite ?subnn ?zext0 in V1.
 have M1:Store.acc 41231%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 32 0 else Store.acc 41232%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) in V1 |- *.
   - change (Store.acc 41231%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 32 0) in V1. exact V1.
   - rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ S0) in V1. exact V1. }
 have S1:size(Store.acc 41231%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32.
 { rewrite M1. case:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));[reflexivity|exact S0]. }
 have [_ Output]:=ScalarNodeProjection.ScalarNodeProjection.reference_node choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 14936%num 41231%num 32 T1 S1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.ReferenceMemoryInstructionBindings.ReferenceMemoryInstructionBindings.statement_by_index 2 Logic.eq_refl)).
 by rewrite Output M1 M0.
Qed.
Theorem instruction_size : size(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32.
Proof.
 rewrite instruction_shape.
 case:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 case:(is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));[reflexivity|by rewrite size_low].
Qed.
End Actual.
Print Assumptions instruction_type.
Print Assumptions instruction_shape.
End ReferenceMemoryInstructionView.
