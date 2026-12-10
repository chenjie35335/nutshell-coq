From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRMscratchWriterGateBindings ActualFlatEdgeView ActualRegisterLane EffectiveWriteIntent ReferenceMscratchReadTypes ValueFlowCertificates ValueFlowTypedTargets.
Module CSRMscratchReferenceReadGates.
Definition frontier (a b:bool) := [::(15513%num,(Fuint 12,from_nat 12 832));(35355%num,(Fuint 1,[::a]));(35786%num,(Fuint 1,[::b]))].
Definition targets:seq VarOrder.T :=[::20013%num;19110%num;18184%num;17251%num;16325%num;15395%num].
Lemma certificate a b : all(fun id=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target id (Fuint 1)[::true]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier a b)CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.flow_ref))targets=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Theorem actual_read_gate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 Store.acc 15513%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 List.In id targets -> Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Address Member.
 have P1:List.In(@Snode VarOrder.T 35355%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 35357%num)(@Econst VarOrder.T(Fuint 1)[::false])))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.bool_pending. unfold CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.bool_nodes;left;reflexivity. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P1.
 have T1:=proj1 N1. change(TE.vtyp 35355%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T1.
 have [a A]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 35355%num _ P1 T1.
 have P2:List.In(@Snode VarOrder.T 35786%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 35788%num)(@Econst VarOrder.T(Fuint 1)[::false])))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.bool_pending. unfold CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.bool_nodes;right;left;reflexivity. }
 have N2:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P2.
 have T2:=proj1 N2. change(TE.vtyp 35786%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T2.
 have [b B]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 35786%num _ P2 T2.
 have AddressType:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view 15513%num ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity).
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier a b).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
   constructor;first exact(conj AddressType Address).
   constructor;first exact(conj T1 A).
   constructor;first exact(conj T2 B). constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.flow_ref.
 { apply List.Forall_forall. move=>st InNodes.
   have Tags:all(fun st=>match st with Snode _ _=>true|_=>false end)CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.flow_ref=true by reflexivity.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags InNodes.
   have Pending:=CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.ref_pending st InNodes.
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending). }
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate a b)Member.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front Equations Check)).
Qed.
Print Assumptions actual_read_gate.
End CSRMscratchReferenceReadGates.
