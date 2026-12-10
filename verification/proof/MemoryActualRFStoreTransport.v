From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFPhaseCorrespondence ReferenceRFActiveEffect.
Module MemoryActualRFStoreTransport.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
(* RF phase correspondence includes Ref next_registers, so merely rewriting
   module_state from current-store equality would be invalid.  The real Ref
   register driver supplies the required next-value transport below. *)
Theorem transport {choices phase0 previous0 inputs0 states0 phase1 previous1 inputs1 states1}
 (left:V.edge_view choices phase0 previous0 inputs0 states0)
 (right:V.edge_view choices phase1 previous1 inputs1 states1):
 A.lane_store left=A.lane_store right ->
 RF.state_relation(V.view_state left) ->RF.state_relation(V.view_state right).
Proof.
 move=>Same Related p d PMember DMember Index.
 have NextLeft:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.actual_next d left DMember.
 have NextRight:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.actual_next d right DMember.
 have NextEqual:Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(C.next_registers(V.view_state left))=
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(C.next_registers(V.view_state right)).
 { by rewrite NextLeft NextRight Same. }
 rewrite -NextEqual.
 change(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(A.lane_store right)=Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(C.next_registers(V.view_state left))).
 rewrite -Same. exact(Related p d PMember DMember Index).
Qed.
End MemoryActualRFStoreTransport.
Print Assumptions MemoryActualRFStoreTransport.transport.
