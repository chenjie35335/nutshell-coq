From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMTrapCSRBindings DUTTValCSRBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module IMCExceptionCSRObservation.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation nextregs := (LoCircuit.LoCircuit.next_registers
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
(* The checker copy samples the preceding architectural register value.
   This statement covers arbitrary values, both reset arms and all events. *)
Theorem machine_copy k :
 Store.acc (DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k true) nextregs=
 low 64 (Store.acc (DUTMTrapCSRBindings.DUTMTrapCSRBindings.reg k) wires).
Proof.
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k true) 64 41545%num
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix k true)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix k true)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_prefix k true)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_suffix k true)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver k true)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split k true)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_split k true)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.is_reg k true)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_before k true)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after k true)
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_after k true).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value
   (DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver k true) choices phase [::]
   (LoFormalExpr.LoFormalExpr.ConnectionBody (DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k true))
   wires (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 injection Value as Same. rewrite -Same in Next.
 cbn[DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver] in Next.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Next.
 exact Next.
Qed.
Theorem tval_copy k :
 Store.acc (DUTTValCSRBindings.DUTTValCSRBindings.target k true) nextregs=
 low 64 (Store.acc (DUTTValCSRBindings.DUTTValCSRBindings.reg k) wires).
Proof.
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view
   (DUTTValCSRBindings.DUTTValCSRBindings.target k true) 64 41545%num
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_prefix k true)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_suffix k true)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_prefix k true)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_suffix k true)
   (DUTTValCSRBindings.DUTTValCSRBindings.driver k true)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_split k true)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_split k true)
   (DUTTValCSRBindings.DUTTValCSRBindings.is_reg k true)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_before k true)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_after k true)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_after k true).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value
   (DUTTValCSRBindings.DUTTValCSRBindings.driver k true) choices phase [::]
   (LoFormalExpr.LoFormalExpr.ConnectionBody (DUTTValCSRBindings.DUTTValCSRBindings.target k true))
   wires (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 injection Value as Same. rewrite -Same in Next.
 cbn[DUTTValCSRBindings.DUTTValCSRBindings.driver] in Next.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Next.
 exact Next.
Qed.
End Actual.
Print Assumptions machine_copy.
Print Assumptions tval_copy.
End IMCExceptionCSRObservation.
