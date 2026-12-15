From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane MemoryQueueStateBindings.
Module MemoryQueueReset.



Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
(* The reset branch is zero even when the unselected node's type has not
   yet been recovered. This follows from the real formal mux semantics. *)
Lemma reset_mux_fitted choices phase path site reset next store types word :
 is_zero (Store.acc reset store)=false ->
 firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path site
 (@Emux VarOrder.T (@Eref VarOrder.T reset) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T next)) store types = Some word ->
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) word = [::false].
Proof.
 move=> Reset Value.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr] in Value.
 rewrite Reset in Value.
 destruct (TE.vtyp next types); inversion Value; subst word;
 unfold firrtl.LoCircuit.LoCircuit.fit, zext; simpl; rewrite ?take0; reflexivity.
Qed.
Theorem queue_state_reset {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) l :
 is_zero (Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reset l) (ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reg l)
 (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false].
Proof.
 move=> Reset.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view
 (MemoryQueueStateBindings.MemoryQueueStateBindings.reg l) 1
 (MemoryQueueStateBindings.MemoryQueueStateBindings.clock l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_prefix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_suffix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_prefix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_suffix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_body l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_split l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_split l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.reg_member l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_before l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_after l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_after l).
 rewrite Next. eapply reset_mux_fitted; [exact Reset|exact Value].
Qed.
Print Assumptions queue_state_reset.
End MemoryQueueReset.
