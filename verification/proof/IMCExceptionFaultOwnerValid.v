From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTEventValidBindings.
From NutProof Require IMCExceptionFaultOwnerBindings IMCExceptionFaultOwnerBus.
Module IMCExceptionFaultOwnerValid.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionFaultOwnerBindings.IMCExceptionFaultOwnerBindings.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp.

Section Edge.
Context {choices phase previous inputs states} (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Local Notation te := (view_types view).

Lemma bit_value id : size (Store.acc id wires) = 1 ->
 Store.acc id wires = [:: ~~is_zero (Store.acc id wires)].
Proof.
 case: (Store.acc id wires)=> [|a [|b t]] //=.
 by case: a.
Qed.
Lemma binary (conjunct:bool) sink lhs rhs a b :
 List.In (@Snode VarOrder.T sink (@Eprim_binop VarOrder.T (if conjunct then Band else Bor)
   (@Eref VarOrder.T lhs) (@Eref VarOrder.T rhs))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp lhs te = Fuint 1 -> TE.vtyp rhs te = Fuint 1 ->
 Store.acc lhs wires = [::a] -> Store.acc rhs wires = [::b] ->
 TE.vtyp sink te = Fuint 1 /\
 Store.acc sink wires = [::if conjunct then a && b else a || b].
Proof.
 move=> In TL TR L R.
 have [T V] := node_legacy choices phase [::] te wires sink _
   (view_nodes view sink _ In) Logic.eq_refl.
 rewrite value_binary in V. cbn [LoFirrtl.type_of_fexpr] in T, V.
 rewrite ?TL ?TR in T. rewrite ?TL ?TR in V. rewrite !value_ref L R in V.
 destruct conjunct,a,b; exact (conj T V).
Qed.

(* The event and trap signals use different parenthesizations of the same
   three input bits. Capture is deliberately not a hypothesis here. *)
Theorem control :
 TE.vtyp 41926%num te = Fuint 1 /\
 Store.acc 41926%num wires = Store.acc 42680%num wires /\
 Store.acc 42680%num wires = [::(~~ is_zero (Store.acc 42038%num wires) ||
   ~~ is_zero (Store.acc 42657%num wires)) && ~~is_zero (Store.acc 41496%num wires)] /\
 Store.acc 42653%num wires = [:: ~~is_zero (Store.acc 42038%num wires) &&
   ~~is_zero (Store.acc 41496%num wires)].
Proof.
 have [TX [x [_ X]]] := view_nodes view 42038%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T 43251%num))
   (statement 41 Logic.eq_refl).
 have [TI [i [_ I]]] := view_nodes view 42657%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T 43327%num))
   (statement 42 Logic.eq_refl).
 change (TE.vtyp 42038%num te = Fuint 1) in TX.
 change (TE.vtyp 42657%num te = Fuint 1) in TI.
 change (Store.acc 42038%num wires = LoCircuit.LoCircuit.fit (Fuint 1) x) in X.
 change (Store.acc 42657%num wires = LoCircuit.LoCircuit.fit (Fuint 1) i) in I.
 have TV := field_type view 41496%num 1 Logic.eq_refl.
 have V := lane_reference_connection view 41496%num 41495%num 1 (statement 45 Logic.eq_refl) TV.
 have Xb := bit_value 42038%num ltac:(by rewrite X fit_uint_low size_low).
 have Ib := bit_value 42657%num ltac:(by rewrite I fit_uint_low size_low).
 have Vb := bit_value 41496%num ltac:(by rewrite V fit_uint_low size_low).
 have [T59 E59] := binary true 42659%num _ _ _ _ (statement 38 Logic.eq_refl) TI TV Ib Vb.
 have [T58 E58] := binary true 42658%num _ _ _ _ (statement 39 Logic.eq_refl) TX TV Xb Vb.
 have [_ E53] := binary true 42653%num _ _ _ _ (statement 36 Logic.eq_refl) TX TV Xb Vb.
 have [TS ES] := binary false 41926%num _ _ _ _ (statement 40 Logic.eq_refl) T59 T58 E59 E58.
 have [TO EO] := binary false 43246%num _ _ _ _ (statement 43 Logic.eq_refl) TX TI Xb Ib.
 have [_ ET] := binary true 42680%num _ _ _ _ (statement 44 Logic.eq_refl) TO TV EO Vb.
 split; first exact TS. split; last exact (conj ET E53).
 rewrite ES ET. by case: (is_zero (Store.acc 42038%num wires));
   case: (is_zero (Store.acc 42657%num wires)); case: (is_zero (Store.acc 41496%num wires)).
Qed.

Lemma reset_alias : Store.acc 41544%num wires = Store.acc 1297%num wires.
Proof.
 rewrite (lane_reference_connection view 41544%num 8010%num 1
   (statement 48 Logic.eq_refl) (field_type view 41544%num 1 Logic.eq_refl)).
 rewrite (lane_reference_connection view 8010%num 1297%num 1
   (statement 49 Logic.eq_refl) (field_type view 8010%num 1 Logic.eq_refl)).
 by rewrite (lane_reference_connection view 1297%num 2%num 1
   (statement 50 Logic.eq_refl) (field_type view 1297%num 1 Logic.eq_refl)) !fit_idempotent.
Qed.
End Edge.

Section Event.
Import DUTEventValidBindings.DUTEventValidBindings.
Lemma valid_step {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1) delay :
 Store.acc (reg delay) (lane_store w) =
 if is_zero (Store.acc 1297%num (lane_store v)) then
   LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (source delay) (lane_store v)) else [::false].
Proof.
 have TypeSrc : TE.vtyp (source delay) (view_types v) = Fuint 1.
 { destruct delay.
   - exact (IMCExceptionFaultOwnerBindings.IMCExceptionFaultOwnerBindings.field_type v 41924%num 1 Logic.eq_refl).
   - exact (proj1 (control v)). }
 have [word [Value Next]] := lane_driver_value v (reg delay) 1 41545%num
   (decl_prefix delay) (decl_suffix delay) (drive_prefix delay) (drive_suffix delay)
   (driver delay) (decl_split delay) (drive_split delay) (is_reg delay)
   (decl_before delay) (decl_after delay) (drive_after delay).
 have Carry := lane_current_carry w (reg delay) 1 41545%num (decl_prefix delay) (decl_suffix delay)
   (view_state v) (view_root v) (decl_split delay) (decl_after delay) (pending_frame delay).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (driver delay) choices p0 [::]
    (LoFormalExpr.LoFormalExpr.ConnectionBody (reg delay)) (lane_store v) (view_types v) Logic.eq_refl) in Value.
 injection Value as Same.
 rewrite Carry Next -Same /driver value_mux.
 cbn [LoFirrtl.type_of_fexpr]. rewrite TypeSrc !value_ref !value_literal (reset_alias v) ?zext0.
 case: (is_zero (Store.acc 1297%num (lane_store v))); reflexivity.
Qed.
End Event.

Theorem event_valid {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2) :
 Store.acc 8462%num (lane_store obs) = [::
   is_zero (Store.acc 1297%num (lane_store ex)) &&
   is_zero (Store.acc 1297%num (lane_store wb)) &&
   ~~is_zero (Store.acc 42680%num (lane_store ex))].
Proof.
 have [_ [Same [Trap _]]] := control ex.
 have A := valid_step ex wb false. have B := valid_step wb obs true.
 cbn [DUTEventValidBindings.DUTEventValidBindings.reg DUTEventValidBindings.DUTEventValidBindings.source] in A, B.
 rewrite (IMCExceptionFaultOwnerBus.IMCExceptionFaultOwnerBus.valid_bus obs) B A Same Trap.
 case: (is_zero (Store.acc 1297%num (lane_store ex)));
 case: (is_zero (Store.acc 1297%num (lane_store wb)));
 case: ((~~ is_zero (Store.acc 42038%num (lane_store ex)) ||
   ~~ is_zero (Store.acc 42657%num (lane_store ex))) && ~~is_zero (Store.acc 41496%num (lane_store ex)));
 reflexivity.
Qed.
Print Assumptions control.
Print Assumptions event_valid.
End IMCExceptionFaultOwnerValid.
