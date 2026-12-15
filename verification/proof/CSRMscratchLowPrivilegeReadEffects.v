From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRMscratchLocalIllegal MscratchReadMath MscratchWriteHold CSRResultWriteback.
Module CSRMscratchLowPrivilegeReadEffects.
Definition illegal_frontier(a b:bool):=[::(43318%num,(Fuint 1,[::false]));(43316%num,(Fuint 1,[::true]));(43314%num,(Fuint 1,[::a]));(43312%num,(Fuint 1,[::b]))].
Lemma illegal_certificate a b:ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 43310%num(Fuint 1)[::a&&b]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(illegal_frontier a b)CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.illegal_nodes)=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem low_mode_local_illegal {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)priv:
 List.In priv[::0;1;2] ->
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 priv ->
 TE.vtyp 43310%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc 43310%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [:: ~~is_zero(Store.acc 43314%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && ~~is_zero(Store.acc 43312%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>Class Address Mode.
 have[TM Map]:=CSRMscratchAddressLookup.CSRMscratchAddressLookup.actual_lookup view Address.
 have Permission:Store.acc 43316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite(CSRMscratchLocalIllegal.CSRMscratchLocalIllegal.actual_permission_aggregate view Address)
 (CSRMscratchAccessFormulas.CSRMscratchAccessFormulas.actual_privilege_compare view Address)Mode.
   exact(MscratchWritePrivilegeSignal.MscratchWritePrivilegeSignal.less_than_three priv Class). }
 have TP:=CSRMscratchLocalIllegal.CSRMscratchLocalIllegal.type1 view 43316%num ltac:(unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 20 right;left;reflexivity).
 have TA:=CSRMscratchLocalIllegal.CSRMscratchLocalIllegal.type1 view 43314%num ltac:(unfold MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 9 right;left;reflexivity).
 have[a A]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 43314%num _ CSRMscratchLocalIllegal.CSRMscratchLocalIllegal.access_pending TA.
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
 have[IllegalType Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front Equations(illegal_certificate a b).
 split;first exact IllegalType. rewrite Value A B. by destruct a,b.
Qed.
(* Read data and held CSR value are exact consequences for every old word;
   no assumption that old mscratch is zero or that the mode is machine. *)
Theorem low_mode_read_and_hold {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)priv:
 List.In priv[::0;1;2] ->Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 priv ->
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 43834%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 Store.acc 42046%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41899%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 41899%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41899%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Class Mode Address Reset.
 have Disabled:=MscratchWritePrivilegeSignal.MscratchWritePrivilegeSignal.low_mode_blocks view priv Class Mode.
 exact(conj Disabled(conj(MscratchReadMath.MscratchReadMath.selected_read view Address)(MscratchWriteHold.MscratchWriteHold.hold view Reset Disabled))).
Qed.
Theorem selected_read_to_wb choices p0 p1 older i0 s0 i1 s1
 (ex:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store ex))=false ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=from_nat 3 3 ->
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=from_nat 12 832 ->
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41899%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)).
Proof.
 move=>Capture FU Address.
 rewrite(CSRResultWriteback.CSRResultWriteback.captured_read_to_wb choices _ _ _ _ _ _ _ ex wb Capture FU).
 exact(MscratchReadMath.MscratchReadMath.selected_read ex Address).
Qed.
End CSRMscratchLowPrivilegeReadEffects.
