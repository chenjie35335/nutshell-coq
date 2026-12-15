From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionPriorityPrefix IMCExceptionSystemVector.
Module IMCExceptionBreakPriority.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque TE.vtyp lo_module_0_stmts LoCircuit.LoCircuit.pending.

(* The DUT breakpoint selector is the last mux in the priority chain.
   Its data is independent of all lower guards, including access faults. *)
Theorem breakpoint {choices phase previous inputs states}
 (ex:edge_view choices phase previous inputs states):
 Store.acc 43311%num (lane_store ex)=[::true] ->
 Store.acc 42652%num (lane_store ex)=from_nat 4 3.
Proof.
 move=>Break.
 have Active:is_zero(Store.acc 43250%num(lane_store ex))=false.
 { by rewrite (IMCExceptionSystemVector.IMCExceptionSystemVector.guard3 ex)
    /IMCExceptionSystemVector.IMCExceptionSystemVector.high Break. }
 have [_ Value]:=node_legacy _ _ _ _ _ 42652%num _
   (view_nodes ex 42652%num (@Emux VarOrder.T (@Eref VarOrder.T 43250%num)
    (@Econst VarOrder.T (Fuint 2) [::true;true]) (@Eref VarOrder.T 43249%num))
    (IMCExceptionPriority.IMCExceptionPriority.member 26 Logic.eq_refl)) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.field_type ex 43249%num 4 Logic.eq_refl)
   Active in Value.
 exact Value.
Qed.
End IMCExceptionBreakPriority.
