From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution.
Module FakeCacheStateConeSlim.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::99448;99453;99454;99455;99457;99458;99460;99461;99463;99464;99467;99468;99472;99473;99474;99475;99476;99477;99479].
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_99448;lo_module_0_stmt_99453;lo_module_0_stmt_99454;lo_module_0_stmt_99455;lo_module_0_stmt_99457;lo_module_0_stmt_99458;lo_module_0_stmt_99460;lo_module_0_stmt_99461;lo_module_0_stmt_99463;lo_module_0_stmt_99464;lo_module_0_stmt_99467;lo_module_0_stmt_99468;lo_module_0_stmt_99472;lo_module_0_stmt_99473;lo_module_0_stmt_99474;lo_module_0_stmt_99475;lo_module_0_stmt_99476;lo_module_0_stmt_99477;lo_module_0_stmt_99479].
Definition frontier (accepted mmio memreq memresp mmioreq mmiodone released a b c:bool) := [::
 (3436%num,(Fuint 3,[::a;b;c]));(3515%num,(Fuint 1,[::accepted]));
 (3437%num,(Fuint 1,[::mmio]));(3513%num,(Fuint 1,[::memreq]));
 (3512%num,(Fuint 1,[::memresp]));(3511%num,(Fuint 1,[::mmioreq]));
 (3509%num,(Fuint 1,[::mmiodone]));(3506%num,(Fuint 1,[::released]))].
Definition next (accepted mmio memreq memresp mmioreq mmiodone released a b c:bool) :=
 if c then (if b then (if a then 7 else 6) else (if a then (if released then 0 else 5) else (if mmiodone then 5 else 4)))
 else (if b then (if a then (if mmioreq then 4 else 3) else (if memresp then 5 else 2))
 else (if a then (if memreq then 2 else 1) else (if accepted then (if mmio then 3 else 1) else 0))).
Definition targets accepted mmio memreq memresp mmioreq mmiodone released a b c := [::(3435%num,(Fuint 3,from_nat 3 (next accepted mmio memreq memresp mmioreq mmiodone released a b c)))].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma certificate accepted mmio memreq memresp mmioreq mmiodone released a b c : all
 (fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier accepted mmio memreq memresp mmioreq mmiodone released a b c) nodes)) (targets accepted mmio memreq memresp mmioreq mmiodone released a b c).
Proof.
 destruct a,b,c.
 - vm_compute; reflexivity.
 - destruct mmioreq; vm_compute; reflexivity.
 - destruct released; vm_compute; reflexivity.
 - destruct memreq; vm_compute; reflexivity.
 - vm_compute; reflexivity.
 - destruct memresp; vm_compute; reflexivity.
 - destruct mmiodone; vm_compute; reflexivity.
 - destruct accepted,mmio; vm_compute; reflexivity.
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.pending.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -selected. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i InList. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds InList).
Qed.
Theorem equations {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (view_types view)
 (LoCircuit.LoCircuit.current_values (view_state view))) nodes.
Proof.
 apply List.Forall_forall. move=> st InList.
 have Tag := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags InList.
 have Present := member st InList. destruct st; try discriminate Tag.
 apply view_nodes. apply snode_is_pending. exact Present.
Qed.
Theorem control_value {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) accepted mmio memreq memresp mmioreq mmiodone released a b c id typ word :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (view_types view) (LoCircuit.LoCircuit.current_values (view_state view)) (frontier accepted mmio memreq memresp mmioreq mmiodone released a b c) ->
 List.In (id,(typ,word)) (targets accepted mmio memreq memresp mmioreq mmiodone released a b c) ->
 TE.vtyp id (view_types view) = typ /\ Store.acc id (LoCircuit.LoCircuit.current_values (view_state view)) = word.
Proof.
 move=> Front InList.
 have Check := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate accepted mmio memreq memresp mmioreq mmiodone released a b c) InList.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (LoCircuit.LoCircuit.current_values (view_state view)) Front (equations view) Check).
Qed.
Print Assumptions control_value.
End FakeCacheStateConeSlim.
