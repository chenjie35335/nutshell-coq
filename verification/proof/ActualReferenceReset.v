From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates.
From NutProof Require ActualReferenceResetBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ActualReferenceReset.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type_1297:TE.vtyp 1297%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact ActualReferenceResetBindings.ActualReferenceResetBindings.initial_1297.
 - exact ActualReferenceResetBindings.ActualReferenceResetBindings.frame_1297. Qed.
Lemma type_7922:TE.vtyp 7922%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact ActualReferenceResetBindings.ActualReferenceResetBindings.initial_7922.
 - exact ActualReferenceResetBindings.ActualReferenceResetBindings.frame_7922. Qed.
Lemma type_8604:TE.vtyp 8604%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact ActualReferenceResetBindings.ActualReferenceResetBindings.initial_8604.
 - exact ActualReferenceResetBindings.ActualReferenceResetBindings.frame_8604. Qed.
Lemma type_8902:TE.vtyp 8902%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact ActualReferenceResetBindings.ActualReferenceResetBindings.initial_8902.
 - exact ActualReferenceResetBindings.ActualReferenceResetBindings.frame_8902. Qed.
Lemma type_8144:TE.vtyp 8144%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact ActualReferenceResetBindings.ActualReferenceResetBindings.initial_8144.
 - exact ActualReferenceResetBindings.ActualReferenceResetBindings.frame_8144. Qed.
Theorem reference_reset_equal :
 Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8902%num 8604%num 1 ltac:(member) type_8902.
 have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8604%num 7922%num 1 ltac:(member) type_8604.
 have E2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7922%num 1297%num 1 ltac:(member) type_7922.
 have E3:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1 ltac:(member) type_1297.
 by rewrite E0 E1 E2 E3 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem physical_reset_equal :
 Store.acc 8144%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8144%num 1297%num 1 ltac:(member) type_8144.
 have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1 ltac:(member) type_1297.
 by rewrite E0 E1 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
Print Assumptions reference_reset_equal.
Print Assumptions physical_reset_equal.
End ActualReferenceReset.
