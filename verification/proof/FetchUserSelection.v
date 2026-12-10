From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchUserSelectionBindings ParameterizedRFTransitionCone.
Module FetchUserSelection.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac field := apply FetchUserSelectionBindings.FetchUserSelectionBindings.field_type;cbn[FetchUserSelectionBindings.FetchUserSelectionBindings.typed_fields List.In];tauto.
Ltac pending := apply FetchUserSelectionBindings.FetchUserSelectionBindings.control_equation_pending;cbn[FetchUserSelectionBindings.FetchUserSelectionBindings.control_equation_statements List.In];tauto.
Theorem actual_user {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 144%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 87)
 (if is_zero(Store.acc 5851%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 5697%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 192%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5791%num(@Emux VarOrder.T(@Eref VarOrder.T 5851%num)(@Eref VarOrder.T 192%num)(@Eref VarOrder.T 5850%num))ltac:(pending).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 5791%num _ Eq(erefl true).
 have TL:TE.vtyp 192%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 87 by field.
 have TR:TE.vtyp 5850%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 87 by field.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TL TR in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TL TR !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Nat.max_id maxnn subnn !zext0 in Value.
 change(Store.acc 5791%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 87)(if ~~is_zero(Store.acc 5851%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 192%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 5850%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value.
 have W144:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 144%num 143%num 87 ltac:(pending)ltac:(field).
 have W143:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 143%num 5791%num 87 ltac:(pending)ltac:(field).
 have W5850:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 5850%num 5759%num 87 ltac:(pending)ltac:(field).
 have W5759:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 5759%num 5697%num 87 ltac:(pending)ltac:(field).
 rewrite W144 W143 Value W5850 W5759.
 destruct(is_zero(Store.acc 5851%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));cbn[negb];rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;reflexivity.
Qed.
Print Assumptions actual_user.
End FetchUserSelection.
