From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualRegisterLane MisaReferencePresenceBindings ReferenceMscratchReadTypes ActualSelectedNodeEquations ValueFlowCertificates ValueFlowTypedTargets.
Module MisaReferencePresenceGates.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module B:=MisaReferencePresenceBindings.MisaReferencePresenceBindings.
Module F:=ValueFlowCertificates.ValueFlowCertificates.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem actual_presence {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)id:
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 ->List.In id B.targets ->
 Store.acc id(A.lane_store view)=[::true].
Proof.
 move=>Address Member.
 have AddrType:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view 15513%num ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity).
 have Front:F.frontier_facts(V.view_types view)(A.lane_store view)B.frontier.
 { unfold F.frontier_facts,B.frontier. constructor;first exact(conj AddrType Address). constructor. }
 have Equations:List.Forall(F.actual_node_equation choices phase[::](V.view_types view)(A.lane_store view))B.statements.
 { apply List.Forall_forall. move=>st InNodes.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ B.source_nodes InNodes.
   have Pending:=B.pending st InNodes. destruct st;try discriminate Tag. exact(V.view_nodes view _ _ Pending). }
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ B.certificate Member.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::]_ _ Front Equations Check)).
Qed.
Print Assumptions actual_presence.
End MisaReferencePresenceGates.
