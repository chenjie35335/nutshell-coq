From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits ITLBMetadataRegisters ITLBMetadataNext ITLBMetadataTypes ITLBMetadataMux ITLBMetadataGuardedMux ITLBMetadataLeaf ITLBMetadataData ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetadataStep.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition copyid(hi lo:bool):VarOrder.T:=if hi then(if lo then 5904%num else 5907%num)else(if lo then 5909%num else 5911%num).
Definition innerid(hi lo:bool):VarOrder.T:=if hi then(if lo then 5899%num else 5901%num)else(if lo then 5902%num else 5903%num).
Definition wayid(hi lo:bool):VarOrder.T:=if hi then(if lo then 5905%num else 5908%num)else(if lo then 5910%num else 5912%num).
Definition constid(hi lo:bool):VarOrder.T:=if hi then(if lo then 5895%num else 5896%num)else(if lo then 5897%num else 5898%num).
Lemma present_copy hi lo:List.In(@Snode VarOrder.T(copyid hi lo)(@Eref VarOrder.T 5906%num))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply(snode_is_pending _ _ _). apply ITLBMetadataTypes.ITLBMetadataTypes.member.
 destruct hi,lo; unfold ITLBMetadataTypes.ITLBMetadataTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma present_inner hi lo:List.In(@Snode VarOrder.T(innerid hi lo)(@Emux VarOrder.T(@Eref VarOrder.T(wayid hi lo))(@Eref VarOrder.T(copyid hi lo))(@Eref VarOrder.T(ITLBMetadataRegisters.ITLBMetadataRegisters.id hi lo))))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply(snode_is_pending _ _ _). apply ITLBMetadataTypes.ITLBMetadataTypes.member.
 destruct hi,lo; unfold ITLBMetadataTypes.ITLBMetadataTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma present_outer hi lo:List.In(@Snode VarOrder.T(ITLBMetadataNext.ITLBMetadataNext.nextid hi lo)(@Emux VarOrder.T(@Eref VarOrder.T 5900%num)(@Eref VarOrder.T(innerid hi lo))(@Eref VarOrder.T(ITLBMetadataRegisters.ITLBMetadataRegisters.id hi lo))))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply(snode_is_pending _ _ _). apply ITLBMetadataTypes.ITLBMetadataTypes.member.
 destruct hi,lo; unfold ITLBMetadataTypes.ITLBMetadataTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma present_const hi lo:List.In(@Snode VarOrder.T(constid hi lo)(@Econst VarOrder.T(Fuint 121)(zeros 121)))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply(snode_is_pending _ _ _). apply ITLBMetadataTypes.ITLBMetadataTypes.member.
 destruct hi,lo; unfold ITLBMetadataTypes.ITLBMetadataTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma present_zero hi lo:List.In(@Snode VarOrder.T(ITLBMetadataNext.ITLBMetadataNext.zeroid hi lo)(@Eref VarOrder.T(constid hi lo)))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply(snode_is_pending _ _ _). apply ITLBMetadataTypes.ITLBMetadataTypes.member.
 destruct hi,lo; unfold ITLBMetadataTypes.ITLBMetadataTypes.nodes; repeat(first[left;reflexivity|right]). Qed.
Lemma old_wire hi lo:check_wire S.table S.base(ITLBMetadataRegisters.ITLBMetadataRegisters.id hi lo)121.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma target_copy hi lo:List.In((copyid hi lo),Fuint 121)ITLBMetadataTypes.ITLBMetadataTypes.targets.
Proof. destruct hi,lo; unfold ITLBMetadataTypes.ITLBMetadataTypes.targets; repeat(first[left;reflexivity|right]). Qed.
Lemma target_inner hi lo:List.In((innerid hi lo),Fuint 121)ITLBMetadataTypes.ITLBMetadataTypes.targets.
Proof. destruct hi,lo; unfold ITLBMetadataTypes.ITLBMetadataTypes.targets; repeat(first[left;reflexivity|right]). Qed.
Lemma target_const hi lo:List.In((constid hi lo),Fuint 121)ITLBMetadataTypes.ITLBMetadataTypes.targets.
Proof. destruct hi,lo; unfold ITLBMetadataTypes.ITLBMetadataTypes.targets; repeat(first[left;reflexivity|right]). Qed.
Lemma target_zero hi lo:List.In((ITLBMetadataNext.ITLBMetadataNext.zeroid hi lo),Fuint 121)ITLBMetadataTypes.ITLBMetadataTypes.targets.
Proof. destruct hi,lo; unfold ITLBMetadataTypes.ITLBMetadataTypes.targets; repeat(first[left;reflexivity|right]). Qed.
Lemma target_outer hi lo:List.In((ITLBMetadataNext.ITLBMetadataNext.nextid hi lo),Fuint 121)ITLBMetadataTypes.ITLBMetadataTypes.targets.
Proof. destruct hi,lo; unfold ITLBMetadataTypes.ITLBMetadataTypes.targets; repeat(first[left;reflexivity|right]). Qed.
Lemma target_data:List.In(5906%num,Fuint 121)ITLBMetadataTypes.ITLBMetadataTypes.targets.
Proof. unfold ITLBMetadataTypes.ITLBMetadataTypes.targets; repeat(first[left;reflexivity|right]). Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem preserves hi lo choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(ITLBMetadataRegisters.ITLBMetadataRegisters.id hi lo)(lane_store view)) ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(ITLBMetadataRegisters.ITLBMetadataRegisters.id hi lo)(C.next_registers(view_state view))).
Proof.
 move=> Init Trace OldGood. have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have OldType:=wire Snap _ 121(old_wire hi lo).
 have CopyType:=ITLBMetadataTypes.ITLBMetadataTypes.typed Snap _ _ (target_copy hi lo).
 have InnerType:=ITLBMetadataTypes.ITLBMetadataTypes.typed Snap _ _ (target_inner hi lo).
 have ConstType:=ITLBMetadataTypes.ITLBMetadataTypes.typed Snap _ _ (target_const hi lo).
 have ZeroType:=ITLBMetadataTypes.ITLBMetadataTypes.typed Snap _ _ (target_zero hi lo).
 have NextType:=ITLBMetadataTypes.ITLBMetadataTypes.typed Snap _ _ (target_outer hi lo).
 have DataType:=ITLBMetadataTypes.ITLBMetadataTypes.typed Snap _ _ target_data.
 have ConstGood:=ITLBMetadataLeaf.ITLBMetadataLeaf.zero view _ (present_const hi lo).
 have ZeroGood:=ITLBMetadataLeaf.ITLBMetadataLeaf.reference view _ _ (present_zero hi lo)ConstType ConstGood.
 apply(ITLBMetadataNext.ITLBMetadataNext.good hi lo view ZeroType NextType ZeroGood).
 apply(ITLBMetadataGuardedMux.ITLBMetadataGuardedMux.references view _ _ _ _ (present_outer hi lo)InnerType OldType).
 - move=> Write.
   have DataGood:=ITLBMetadataData.ITLBMetadataData.good choices init start xs phase previous sample states view Init Trace Write.
   have CopyGood:=ITLBMetadataLeaf.ITLBMetadataLeaf.reference view _ _ (present_copy hi lo)DataType DataGood.
   exact(ITLBMetadataMux.ITLBMetadataMux.references view _ _ _ _ (present_inner hi lo)CopyType OldType CopyGood OldGood).
 - move=> _. exact OldGood.
Qed.
Print Assumptions preserves.
End ITLBMetadataStep.
