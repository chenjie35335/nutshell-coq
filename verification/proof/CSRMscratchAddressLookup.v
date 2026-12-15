From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRMscratchAddressLookupBindings ActualFlatEdgeView ActualRegisterLane MscratchWritePrivilegeBindings ValueFlowCertificates ValueFlowTypedTargets.
Module CSRMscratchAddressLookup.
Definition frontier:seq(VarOrder.T*(fgtyp*bits)) :=[::(43683%num,(Fuint 12,from_nat 12 832))].
Lemma certificate : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 43318%num(Fuint 1)[::false]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow frontier CSRMscratchAddressLookupBindings.CSRMscratchAddressLookupBindings.statements)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Theorem actual_lookup {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 TE.vtyp 43318%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc 43318%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Address.
 have PA:List.In(@Snode VarOrder.T 43683%num(@Eprim_unop VarOrder.T(Uextr 11 0)(@Eref VarOrder.T 41540%num)))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.pending. unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements;left;reflexivity. }
 have TA:=proj1(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ PA).
 change(TE.vtyp 43683%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12)in TA.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)frontier.
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier. constructor;first exact(conj TA Address). constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))CSRMscratchAddressLookupBindings.CSRMscratchAddressLookupBindings.statements.
 { apply List.Forall_forall. move=>st Member.
   have Tags:all(fun st=>match st with Snode _ _=>true|_=>false end)CSRMscratchAddressLookupBindings.CSRMscratchAddressLookupBindings.statements=true by reflexivity.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
   have Pending:=CSRMscratchAddressLookupBindings.CSRMscratchAddressLookupBindings.pending st Member.
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending). }
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front Equations certificate).
Qed.
Theorem actual_lookup_present {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 Store.acc 43318%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof. move=>Address. exact(proj2(actual_lookup view Address)). Qed.
Theorem actual_lookup_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 TE.vtyp 43318%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. move=>Address. exact(proj1(actual_lookup view Address)). Qed.
Print Assumptions actual_lookup.
Print Assumptions actual_lookup_present.
End CSRMscratchAddressLookup.
