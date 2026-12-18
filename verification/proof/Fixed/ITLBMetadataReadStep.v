From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits ITLBMetadataRegisters ITLBMetadataNext ITLBMetadataTypes ITLBMetadataMux ITLBMetadataGuardedMux ITLBMetadataLeaf ITLBMetadataData ITLBMetadataHistory ITLBMetadataReadRegisters ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetadataReadStep.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition nextid(hi lo:bool):VarOrder.T:=if hi then(if lo then 5710%num else 5712%num)else(if lo then 5714%num else 5716%num).
Definition inputid(hi lo:bool):VarOrder.T:=if hi then(if lo then 5874%num else 5876%num)else(if lo then 5877%num else 5878%num).
Definition position(hi lo:bool):nat:=if hi then(if lo then 96626 else 96625)else(if lo then 96624 else 96623).
Definition input_position(hi lo:bool):nat:=if hi then(if lo then 96610 else 96609)else(if lo then 96608 else 96607).
Definition node_body(hi lo:bool):fexpr VarOrder.T:=@Emux VarOrder.T(@Eref VarOrder.T 5875%num)(@Eref VarOrder.T(inputid hi lo))(@Eref VarOrder.T(ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.id hi lo)).
Lemma node_present hi lo:List.In(@Snode VarOrder.T(nextid hi lo)(node_body hi lo))lo_module_0_stmts.
Proof.
 have Bound:all(fun i=>i<size lo_module_0_stmts)[::position hi lo].
 { destruct hi,lo; vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::position hi lo]).
 - move=> i M. exact(N.all_list_member _ _ _ _ Bound M).
 - have Selected:map(nth (@Sskip VarOrder.T)lo_module_0_stmts)[::position hi lo]=[::@Snode VarOrder.T(nextid hi lo)(node_body hi lo)].
   { destruct hi,lo; vm_compute; reflexivity. }
   rewrite Selected. by left.
Qed.
Lemma input_path hi lo:chain S.table S.base regs 121(inputid hi lo)(ITLBMetadataRegisters.ITLBMetadataRegisters.id hi lo)[::input_position hi lo].
Proof. destruct hi,lo; vm_compute; repeat split; reflexivity. Qed.
Lemma input_wire hi lo:check_wire S.table S.base(inputid hi lo)121.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma old_wire hi lo:check_wire S.table S.base(ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.id hi lo)121.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem preserves hi lo choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.id hi lo)(lane_store view)) ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.id hi lo)(C.next_registers(view_state view))).
Proof.
 move=> Init Trace OldGood. have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have InputType:=wire Snap _ 121(input_wire hi lo).
 have OldType:=wire Snap _ 121(old_wire hi lo).
 have InputGood:TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(inputid hi lo)(lane_store view)).
 { rewrite(path_value Snap 121 _ _ _ (input_path hi lo)).
   apply(TLBAccessedBits.TLBAccessedBits.fit_entry_good 121 _ Logic.eq_refl).
   exact(ITLBMetadataHistory.ITLBMetadataHistory.current hi lo choices init start xs phase previous sample states view Init Trace). }
 have Pending:=snode_is_pending _ _ _ (node_present hi lo).
 have NodeGood:=ITLBMetadataMux.ITLBMetadataMux.references view _ _ _ _ Pending InputType OldType InputGood OldGood.
 have[NodeType _]:=view_nodes view _ _ Pending.
 cbn[node_body LoFirrtl.type_of_fexpr]in NodeType. rewrite InputType OldType in NodeType.
 have[word[Value Saved]]:=ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.next_driver hi lo view.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.body hi lo)choices phase[::]_ (lane_store view)(view_types view)Logic.eq_refl)in Value.
 unfold ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.body in Value. fold(nextid hi lo)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 injection Value as Eq. rewrite Saved -Eq.
 exact(TLBAccessedBits.TLBAccessedBits.fit_entry_good 121 _ Logic.eq_refl NodeGood).
Qed.
Print Assumptions preserves.
End ITLBMetadataReadStep.
