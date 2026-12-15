From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMCExceptionFaultOwnerBindings.
Module IMCExceptionFaultOwnerBus.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionFaultOwnerBindings.IMCExceptionFaultOwnerBindings.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp.

Section Bus.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Lemma alias_node sink src w :
 List.In (@Snode VarOrder.T sink (@Eref VarOrder.T src)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 (src,w) \in fields ->
 Store.acc sink wires = LoCircuit.LoCircuit.fit (Fuint w) (Store.acc src wires).
Proof.
 move=> In Typed.
 have [_ Value] := node_legacy choices phase [::] (view_types view) wires _ _
   (view_nodes view sink (@Eref VarOrder.T src) In) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 by rewrite (field_type view src w Typed) value_ref in Value.
Qed.
Lemma cause_node :
 Store.acc 42034%num wires = LoCircuit.LoCircuit.fit (Fuint 64)
 (LoFirrtl.eunop_op (Upad 64) (Fuint 4) (Store.acc 41919%num wires)).
Proof.
 have Eq := view_nodes view 42034%num (@Eprim_unop VarOrder.T (Upad 64) (@Eref VarOrder.T 41919%num))
   (statement 7 Logic.eq_refl).
 have [_ V] := node_legacy choices phase [::] (view_types view) wires _ _ Eq Logic.eq_refl.
 have Unary op e : LoCircuit.LoCircuit.value (@Eprim_unop VarOrder.T op e) wires (view_types view) =
   LoFirrtl.eunop_op op (LoFirrtl.type_of_fexpr e (view_types view))
     (LoCircuit.LoCircuit.value e wires (view_types view)).
 { unfold LoCircuit.LoCircuit.value. simpl.
   destruct (expression_without_memory_preserves_register_store e Store.empty wires (view_types view)) as [word Value].
   by rewrite Value. }
 rewrite Unary value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (field_type view 41919%num 4 Logic.eq_refl) in V. exact V.
Qed.
Lemma valid_bus : Store.acc 8462%num wires =
 LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc 41925%num wires).
Proof.
 rewrite (lane_reference_connection view 8462%num 8461%num 1
   (statement 6 Logic.eq_refl) (field_type view 8462%num 1 Logic.eq_refl)).
 rewrite (alias_node 8461%num 7770%num 1 (statement 5 Logic.eq_refl) Logic.eq_refl).
 rewrite (lane_reference_connection view 7770%num 7769%num 1
   (statement 4 Logic.eq_refl) (field_type view 7770%num 1 Logic.eq_refl)).
 rewrite (alias_node 7769%num 8217%num 1 (statement 3 Logic.eq_refl) Logic.eq_refl).
 rewrite (lane_reference_connection view 8217%num 41665%num 1
   (statement 2 Logic.eq_refl) (field_type view 8217%num 1 Logic.eq_refl)).
 rewrite (lane_reference_connection view 41665%num 42036%num 1
   (statement 1 Logic.eq_refl) (field_type view 41665%num 1 Logic.eq_refl)).
 rewrite (alias_node 42036%num 41925%num 1 (statement 0 Logic.eq_refl) Logic.eq_refl).
 by rewrite !fit_idempotent.
Qed.
Lemma cause_bus : Store.acc 8458%num wires =
 LoCircuit.LoCircuit.fit (Fuint 64) (LoFirrtl.eunop_op (Upad 64) (Fuint 4) (Store.acc 41919%num wires)).
Proof.
 rewrite (lane_reference_connection view 8458%num 8457%num 64
   (statement 13 Logic.eq_refl) (field_type view 8458%num 64 Logic.eq_refl)).
 rewrite (alias_node 8457%num 7766%num 64 (statement 12 Logic.eq_refl) Logic.eq_refl).
 rewrite (lane_reference_connection view 7766%num 7765%num 64
   (statement 11 Logic.eq_refl) (field_type view 7766%num 64 Logic.eq_refl)).
 rewrite (alias_node 7765%num 8215%num 64 (statement 10 Logic.eq_refl) Logic.eq_refl).
 rewrite (lane_reference_connection view 8215%num 41663%num 64
   (statement 9 Logic.eq_refl) (field_type view 8215%num 64 Logic.eq_refl)).
 rewrite (lane_reference_connection view 41663%num 42034%num 64
   (statement 8 Logic.eq_refl) (field_type view 41663%num 64 Logic.eq_refl)).
 rewrite cause_node.
 by rewrite !fit_idempotent.
Qed.
Lemma pc_bus : Store.acc 8456%num wires =
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41916%num wires).
Proof.
 rewrite (lane_reference_connection view 8456%num 8455%num 64
   (statement 20 Logic.eq_refl) (field_type view 8456%num 64 Logic.eq_refl)).
 rewrite (alias_node 8455%num 7764%num 64 (statement 19 Logic.eq_refl) Logic.eq_refl).
 rewrite (lane_reference_connection view 7764%num 7763%num 64
   (statement 18 Logic.eq_refl) (field_type view 7764%num 64 Logic.eq_refl)).
 rewrite (alias_node 7763%num 8214%num 64 (statement 17 Logic.eq_refl) Logic.eq_refl).
 rewrite (lane_reference_connection view 8214%num 41662%num 64
   (statement 16 Logic.eq_refl) (field_type view 8214%num 64 Logic.eq_refl)).
 rewrite (lane_reference_connection view 41662%num 42033%num 64
   (statement 15 Logic.eq_refl) (field_type view 41662%num 64 Logic.eq_refl)).
 rewrite (alias_node 42033%num 41916%num 64 (statement 14 Logic.eq_refl) Logic.eq_refl).
 by rewrite !fit_idempotent.
Qed.
Lemma instruction_bus : Store.acc 8454%num wires =
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41914%num wires).
Proof.
 rewrite (lane_reference_connection view 8454%num 8453%num 64
   (statement 27 Logic.eq_refl) (field_type view 8454%num 64 Logic.eq_refl)).
 rewrite (alias_node 8453%num 7762%num 64 (statement 26 Logic.eq_refl) Logic.eq_refl).
 rewrite (lane_reference_connection view 7762%num 7761%num 64
   (statement 25 Logic.eq_refl) (field_type view 7762%num 64 Logic.eq_refl)).
 rewrite (alias_node 7761%num 8213%num 64 (statement 24 Logic.eq_refl) Logic.eq_refl).
 rewrite (lane_reference_connection view 8213%num 41661%num 64
   (statement 23 Logic.eq_refl) (field_type view 8213%num 64 Logic.eq_refl)).
 rewrite (lane_reference_connection view 41661%num 42032%num 64
   (statement 22 Logic.eq_refl) (field_type view 41661%num 64 Logic.eq_refl)).
 rewrite (alias_node 42032%num 41914%num 64 (statement 21 Logic.eq_refl) Logic.eq_refl).
 by rewrite !fit_idempotent.
Qed.
Lemma instruction_input : Store.acc 41537%num wires =
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 7678%num wires).
Proof.
 rewrite (lane_reference_connection view 41537%num 8008%num 64
   (statement 28 Logic.eq_refl) (field_type view 41537%num 64 Logic.eq_refl)).
 rewrite (lane_reference_connection view 8008%num 7678%num 64
   (statement 29 Logic.eq_refl) (field_type view 8008%num 64 Logic.eq_refl)).
 by rewrite fit_idempotent.
Qed.
End Bus.

Section Delay.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Theorem event_instruction :
 Store.acc 8454%num (lane_store obs) = low 64 (Store.acc 7678%num (lane_store ex)).
Proof.
 have E := payload_delay ex wb obs Instruction. cbn [target origin width] in E.
 by rewrite (instruction_bus obs) E (instruction_input ex) !fit_idempotent fit_uint_low.
Qed.
Theorem event_pc_raw :
 Store.acc 8456%num (lane_store obs) = low 64 (Store.acc 41917%num (lane_store ex)).
Proof.
 have E := payload_delay ex wb obs PC. cbn [target origin width] in E.
 by rewrite (pc_bus obs) E fit_idempotent fit_uint_low.
Qed.
Theorem event_cause_raw :
 Store.acc 8458%num (lane_store obs) = zext 60 (low 4 (Store.acc 41920%num (lane_store ex))).
Proof.
 have E := payload_delay ex wb obs Cause. cbn [target origin width] in E.
 rewrite (cause_bus obs) E !fit_uint_low. cbn [LoFirrtl.eunop_op]. rewrite size_low.
 change (low 64 (zext 60 (low 4 (Store.acc 41920%num (lane_store ex)))) =
   zext 60 (low 4 (Store.acc 41920%num (lane_store ex)))).
 have Size : size (zext 60 (low 4 (Store.acc 41920%num (lane_store ex)))) = 64
   by rewrite size_zext size_low.
 by rewrite -Size low_size.
Qed.
End Delay.
Print Assumptions event_instruction.
Print Assumptions event_pc_raw.
Print Assumptions event_cause_raw.
End IMCExceptionFaultOwnerBus.
