From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane.
From NutTLB Require Import TLBObservationBindings TLBObservedZeroSemantics.

Module TLBObservationActualNode.
Lemma comparison_at_actual_edge
  {choices phase previous inputs states}
  (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view
    choices phase previous inputs states) source sink width :
  (width = 1 \/ width = 7 \/ width = 64) ->
  List.In (@Snode VarOrder.T sink
    (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T source)
      (@Econst VarOrder.T (Fuint 1) [::false])))
    TLBObservationBindings.TLBObservationBindings.statements ->
  TE.vtyp source (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint width ->
  Store.acc source (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq width false ->
  Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
  move=> Width Member Typ Zero.
  apply (TLBObservedZeroSemantics.TLBObservedZeroSemantics.zero_comparison
    choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
    (ActualRegisterLane.ActualRegisterLane.lane_store view) source sink width
    Width Typ Zero).
  apply (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).
  exact (TLBObservationBindings.TLBObservationBindings.node_pending _ _ Member).
Qed.
End TLBObservationActualNode.
