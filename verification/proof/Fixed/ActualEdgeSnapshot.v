From NutFixed Require SharedCircuitAliases.
From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerSnapshot.
Module ActualEdgeSnapshot.
Export SharedCircuitAliases.ExportCircuit.
Module S := CheckerSnapshot.CheckerSnapshot.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Lemma snap {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) :
 S.snapshot choices phase states (view_state v) (view_types v).
Proof.
 constructor; first exact (view_root v).
 - move=> x Absent. apply S.find_type.
   have Frame := S.no_node x Absent. unfold nut_pending in Frame.
   unfold S.base. exact (S.X.x0_settle_type_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (view_settle v) Frame).
 - move=> x e Present. exact (view_nodes v _ _ (snode_is_pending _ _ _ Present)).
 - exact (view_connections v).
Qed.
Lemma fit_bit word : exists b, C.fit (Fuint 1) word = [::b].
Proof.
 destruct word as [|b tail]; [exists false|exists b]; unfold C.fit,zext;
 simpl; rewrite ?take0; reflexivity.
Qed.
Lemma node_bit {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) sink body :
 List.In (@Snode VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 TE.vtyp sink (view_types view) = Fuint 1 ->
 exists b, Store.acc sink (lane_store view) = [::b].
Proof.
 move=> Member Typ.
 have [NodeType [word [Value Sink]]] := view_nodes view sink body Member.
 rewrite Sink -NodeType Typ. exact (fit_bit word).
Qed.
Print Assumptions snap.
Print Assumptions node_bit.
End ActualEdgeSnapshot.
