From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel DUTMULResultBindings ActualFlatEdgeView ActualRegisterLane NutCoreValidIfEdgeTypes ValueFlowCertificates ValueFlowTypedTargets TypeFlowCertificates LoExpressionFacts ParameterizedRFTransitionCone MemoryQueueControlStep.
From NutProof Require Import DUTMULResultTypes.
From NutProof Require DUTMULResultFacts.
Module DUTMULHighResultFacts.

Inductive operation:=SignedSigned|SignedUnsigned|UnsignedUnsigned.
Definition tag op:=match op with SignedSigned=>1|SignedUnsigned=>2|UnsignedUnsigned=>3 end.
Definition frontier op:=[::(41547%num,(Fuint 7,from_nat 7(tag op)))].
Definition fields:seq(VarOrder.T*bool):=[::(44382%num,false);(44427%num,false);(44440%num,false)].
Lemma certificate op:all(fun field=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1(Fuint 1)[::field.2]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) NutProof.DUTMULResultFacts.DUTMULResultFacts.control_nodes))fields=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Theorem control_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op identifier bit:
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(tag op) ->
 List.In(identifier,bit)fields -> Store.acc identifier(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=>Function Member.
 have Frontiers:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier op).
 { constructor;last constructor. split;last exact Function.
   apply(NutProof.DUTMULResultFacts.DUTMULResultFacts.type7 view). cbn[DUTMULResultBindings.DUTMULResultBindings.targets7 List.In];tauto. }
 have Equations:=NutProof.DUTMULResultFacts.DUTMULResultFacts.actual_nodes view NutProof.DUTMULResultFacts.DUTMULResultFacts.control_nodes NutProof.DUTMULResultFacts.DUTMULResultFacts.control_tags NutProof.DUTMULResultFacts.DUTMULResultFacts.control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate op) Member.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)Frontiers Equations Check)).
Qed.
Print Assumptions control_value.
End DUTMULHighResultFacts.
