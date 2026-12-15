From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRMscratchLocalIllegalBindings CSRMscratchAddressLookup CSRMscratchAccessFormulas ActualFlatEdgeView ActualRegisterLane ActualSelectedNodeEquations MscratchWritePrivilegeBindings MscratchWritePrivilegeSignal MscratchReadWriteAddressSignal TypeFlowCertificates EffectiveWriteIntent ValueFlowCertificates ValueFlowTypedTargets.
Module CSRMscratchLocalIllegal.
Definition permission_frontier(p a b:bool):=[::(43683%num,(Fuint 12,from_nat 12 832));(44028%num,(Fuint 1,[::p]));(43314%num,(Fuint 1,[::a]));(44029%num,(Fuint 1,[::b]))].
Lemma permission_certificate p a b:ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 43316%num(Fuint 1)[::p]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(permission_frontier p a b)CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.permission_nodes)=true.
Proof. destruct p,a,b;vm_compute;reflexivity. Qed.
Definition illegal_frontier(a b:bool):=[::(43318%num,(Fuint 1,[::false]));(43316%num,(Fuint 1,[::false]));(43314%num,(Fuint 1,[::a]));(43312%num,(Fuint 1,[::b]))].
Lemma illegal_certificate a b:ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 43310%num(Fuint 1)[::false]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(illegal_frontier a b)CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.illegal_nodes)=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Lemma type1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In id MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1 ->
 TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member.
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.source_nodes MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.pending.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier.
   constructor;first exact(MscratchReadWriteAddressSignal.MscratchReadWriteAddressSignal.wire_type view).
   constructor;first exact(MscratchWritePrivilegeSignal.MscratchWritePrivilegeSignal.mode_type view). constructor. }
 exact(TypeFlowCertificates.checked_type_targets_sound _ _ _ _ _ Front Equations MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.cert1 id Member).
Qed.
Lemma access_pending:List.In(@Snode VarOrder.T 43314%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44040%num)(@Eref VarOrder.T 44039%num)))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.pending. unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements;do 10 right;left;reflexivity. Qed.
Lemma readonly_write_pending:List.In(@Snode VarOrder.T 44029%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44031%num)(@Econst VarOrder.T(Fuint 1)[::false])))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.pending. unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements;do 21 right;left;reflexivity. Qed.
Lemma privilege_pending:List.In(@Snode VarOrder.T 44028%num(@Eprim_binop VarOrder.T(Bcomp Blt)(@Eref VarOrder.T 41960%num)(@Eref VarOrder.T 44038%num)))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.pending. unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements;do 12 right;left;reflexivity. Qed.
Theorem actual_permission_aggregate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 Store.acc 43316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 44028%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Address.
 have TP:=type1 view 44028%num ltac:(unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 10 right;left;reflexivity).
 have TA:=type1 view 43314%num ltac:(unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 9 right;left;reflexivity).
 have TB:=type1 view 44029%num ltac:(unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 18 right;left;reflexivity).
 have[p P]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 44028%num _ privilege_pending TP.
 have[a A]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 43314%num _ access_pending TA.
 have[b B]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 44029%num _ readonly_write_pending TB.
 have TAddress:=proj1(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43683%num(@Eprim_unop VarOrder.T(Uextr 11 0)(@Eref VarOrder.T 41540%num))ltac:(apply MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.pending;unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements;left;reflexivity)).
 change(TE.vtyp 43683%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12)in TAddress.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(permission_frontier p a b).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,permission_frontier.
   constructor;first exact(conj TAddress Address). constructor;first exact(conj TP P).
   constructor;first exact(conj TA A). constructor;first exact(conj TB B). constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.permission_nodes.
 { apply List.Forall_forall. move=>st Member.
   have Tags:all(fun st=>match st with Snode _ _=>true|_=>false end)CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.permission_nodes=true by reflexivity.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
   have Pending:=CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.permission_pending st Member.
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending). }
 have Value:=proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front Equations(permission_certificate p a b)).
 by rewrite Value P.
Qed.
Theorem actual_local_illegal {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 ->
 TE.vtyp 43310%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc 43310%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Address Mode.
 have[TM Map]:=CSRMscratchAddressLookup.CSRMscratchAddressLookup.actual_lookup view Address.
 have Permission:Store.acc 43316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite(actual_permission_aggregate view Address)(CSRMscratchAccessFormulas.CSRMscratchAccessFormulas.machine_access_privilege_clear view Address Mode).
 have TP:=type1 view 43316%num ltac:(unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 20 right;left;reflexivity).
 have TA:=type1 view 43314%num ltac:(unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 9 right;left;reflexivity).
 have[a A]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 43314%num _ access_pending TA.
 have PC:List.In(@Snode VarOrder.T 43312%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 41494%num)(@Econst VarOrder.T(Fuint 1)[::false])))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.config_pending. unfold CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.config_node;left;reflexivity. }
 have TC:=proj1(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ PC).
 change(TE.vtyp 43312%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in TC.
 have[b B]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 43312%num _ PC TC.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(illegal_frontier a b).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,illegal_frontier.
   constructor;first exact(conj TM Map). constructor;first exact(conj TP Permission).
   constructor;first exact(conj TA A). constructor;first exact(conj TC B). constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.illegal_nodes.
 { apply List.Forall_forall. move=>st Member.
   have Tags:all(fun st=>match st with Snode _ _=>true|_=>false end)CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.illegal_nodes=true by reflexivity.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
   have Pending:=CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.illegal_pending st Member.
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending). }
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front Equations(illegal_certificate a b)).
Qed.
Theorem actual_local_illegal_clear {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 ->
 Store.acc 43310%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof. move=>Address Mode. exact(proj2(actual_local_illegal view Address Mode)). Qed.
Print Assumptions actual_permission_aggregate.
Print Assumptions actual_local_illegal_clear.
End CSRMscratchLocalIllegal.
