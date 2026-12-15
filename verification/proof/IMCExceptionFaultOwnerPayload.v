From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMCExceptionFaultOwnerBindings IMCExceptionFaultOwnerBus IMCExceptionFaultOwnerValid.
From NutProof Require IMCExceptionTrapBindings IMCExceptionTrapPayload.
Module IMCExceptionFaultOwnerPayload.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionFaultOwnerBindings.IMCExceptionFaultOwnerBindings.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp.
Import IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.
Import IMCExceptionFaultOwnerBus.IMCExceptionFaultOwnerBus.

Section Edge.
Context {choices phase previous inputs states} (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Local Notation te := (view_types view).

Lemma same_pc :
 Store.acc 41917%num wires = Store.acc 42794%num wires.
Proof.
 have Typ := field_type view 41536%num 39 Logic.eq_refl.
 have PC := lane_reference_connection view 41536%num 8007%num 39 (statement 30 Logic.eq_refl) Typ.
 rewrite fit_uint_low in PC.
 have Width : size (Store.acc 41536%num wires) = 39 by rewrite PC size_low.
 rewrite (IMCExceptionTrapPayload.IMCExceptionTrapPayload.epc_payload view) -PC.
 apply (proj2 (LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.value choices phase [::] te wires
   41536%num 42651%num 42650%num 42649%num 41917%num 38 25 Typ Width
   (view_nodes view 42651%num (@Eprim_unop VarOrder.T (Uextr 38 38) (@Eref VarOrder.T 41536%num))
     (statement 32 Logic.eq_refl))
   (view_nodes view 42650%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T 42651%num))
     (statement 33 Logic.eq_refl))
   (view_nodes view 42649%num (@Emux VarOrder.T (@Eref VarOrder.T 42650%num)
     (@Econst VarOrder.T (Fuint 25) (ones 25)) (@Econst VarOrder.T (Fuint 25) (zeros 25)))
     (statement 34 Logic.eq_refl))
   (view_nodes view 41917%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T 42649%num)
     (@Eref VarOrder.T 41536%num)) (statement 35 Logic.eq_refl)))).
Qed.

Lemma sync_cause :
 is_zero (Store.acc 41496%num wires) = false ->
 is_zero (Store.acc 42038%num wires) = false ->
 Store.acc 41920%num wires = low 4 (Store.acc 42652%num wires).
Proof.
 move=> Live Fault.
 have [_ [_ [_ Gate]]] := control view.
 rewrite Live Fault in Gate.
 have Eq := view_nodes view 41920%num (@Emux VarOrder.T (@Eref VarOrder.T 42653%num)
   (@Eref VarOrder.T 42652%num) (@Econst VarOrder.T (Fuint 1) [::false]))
   (statement 37 Logic.eq_refl).
 have [_ V] := node_legacy choices phase [::] te wires _ _ Eq Logic.eq_refl.
 rewrite value_mux !value_ref Gate in V.
 cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (IMCExceptionTrapBindings.IMCExceptionTrapBindings.field_type view 42652%num 4 Logic.eq_refl) in V.
 change (Store.acc 41920%num wires = LoCircuit.LoCircuit.fit (Fuint 4) (zext 0 (Store.acc 42652%num wires))) in V.
 by rewrite V zext0 fit_uint_low.
Qed.

Lemma flush_alias :
 Store.acc 7951%num wires = Store.acc 8320%num wires.
Proof.
 have F := lane_reference_connection view 7951%num 7950%num 1
   (statement 52 Logic.eq_refl) (field_type view 7951%num 1 Logic.eq_refl).
 have [_ A] := node_legacy choices phase [::] te wires _ _
   (view_nodes view 7950%num (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T 1072%num))
      (statement 51 Logic.eq_refl)) Logic.eq_refl.
 have [_ B] := node_legacy choices phase [::] te wires _ _
   (view_nodes view 8320%num (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T 1072%num))
      (statement 53 Logic.eq_refl)) Logic.eq_refl.
 rewrite F A B. exact (fit_idempotent 1 _).
Qed.

Lemma active_to_live :
 Store.acc 8009%num wires = [::true] ->
 Store.acc 7951%num wires = [::false] ->
 is_zero (Store.acc 41496%num wires) = false.
Proof.
 move=> Live Flush.
 have F := view_nodes view 41799%num (@Eprim_binop VarOrder.T (Bcomp Beq)
   (@Eref VarOrder.T 7951%num) (@Econst VarOrder.T (Fuint 1) [::false])) (statement 47 Logic.eq_refl).
 have [T A] := node_legacy choices phase [::] te wires _ _ F Logic.eq_refl.
 change (TE.vtyp 41799%num te = Fuint 1) in T.
 rewrite value_binary value_ref value_literal in A.
 cbn [LoFirrtl.type_of_fexpr] in A. rewrite (field_type view 7951%num 1 Logic.eq_refl) Flush in A.
 change (Store.acc 41799%num wires = [::true]) in A.
 have [_ Gate] := binary view true 41495%num 8009%num 41799%num true true
   (statement 46 Logic.eq_refl) (field_type view 8009%num 1 Logic.eq_refl) T Live A.
 by rewrite (lane_reference_connection view 41496%num 41495%num 1
   (statement 45 Logic.eq_refl) (field_type view 41496%num 1 Logic.eq_refl)) Gate.
Qed.
End Edge.

(* No capture or opcode premise is needed to identify the EX sample.
   Keep both reset controls distinct from the unconditional payload delay. *)
Theorem synchronous_event {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2) :
 is_zero (Store.acc 41496%num (lane_store ex)) = false ->
 is_zero (Store.acc 42038%num (lane_store ex)) = false ->
 Store.acc 8462%num (lane_store obs) = [::
   is_zero (Store.acc 1297%num (lane_store ex)) && is_zero (Store.acc 1297%num (lane_store wb))] /\
 Store.acc 8458%num (lane_store obs) = zext 60 (low 4 (Store.acc 42652%num (lane_store ex))) /\
 Store.acc 8456%num (lane_store obs) = low 64 (Store.acc 42794%num (lane_store ex)) /\
 Store.acc 8454%num (lane_store obs) = low 64 (Store.acc 7678%num (lane_store ex)).
Proof.
 move=> Live Fault.
 have [_ [_ [Trap _]]] := control ex.
 rewrite Live Fault in Trap.
 split.
 - rewrite (event_valid ex wb obs) Trap. by rewrite andbT.
 split.
 - by rewrite (event_cause_raw ex wb obs) (sync_cause ex Live Fault) (low_low _ (leqnn 4)).
 split.
 - by rewrite (event_pc_raw ex wb obs) (same_pc ex).
 - exact (event_instruction ex wb obs).
Qed.
Print Assumptions synchronous_event.
End IMCExceptionFaultOwnerPayload.
