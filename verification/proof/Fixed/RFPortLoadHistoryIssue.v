From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortLoadBindings RFPortLoadRoute RFPortLoadReference RFPortLoadSelect RFPortLoadOffset RFPortLoadPartial RFPortLoadReferenceShift.
Module RFLoadImmBindings.



Strategy -100 [nut_pending nut_initial_known].
Inductive lane := Immediate.
Definition reg (l:lane) : VarOrder.T := match l with Immediate=>7570%num end.
Definition width (l:lane) : nat := 64.
Definition clock (l:lane) : VarOrder.T := 1298%num.
Definition next_node (l:lane) : VarOrder.T := match l with Immediate=>7569%num end.
Definition drive_body (l:lane) := @Eref VarOrder.T(next_node l).
Definition decl_position (l:lane) : nat := match l with Immediate=>93425 end.
Definition decl_prefix (l:lane) := take (decl_position l) lo_module_0_stmts.
Definition decl_suffix (l:lane) := drop (decl_position l).+1 lo_module_0_stmts.
Definition drive_position (l:lane) : nat := match l with Immediate=>94553 end.
Definition drive_prefix (l:lane) := take (drive_position l) lo_module_0_stmts.
Definition drive_suffix (l:lane) := drop (drive_position l).+1 lo_module_0_stmts.
Lemma decl_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (decl_position l) =
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) (width l) (clock l)).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (drive_position l) =
 @Sfcnct VarOrder.T (reg l) (drive_body l).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_bound l : decl_position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_bound l : drive_position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_split l : lo_module_0_stmts = decl_prefix l ++
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) (width l) (clock l)) :: decl_suffix l.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (decl_bound l)) (decl_nth l). reflexivity. Qed.
Lemma drive_split l : lo_module_0_stmts = drive_prefix l ++
 @Sfcnct VarOrder.T (reg l) (drive_body l) :: drive_suffix l.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (drive_bound l)) (drive_nth l). reflexivity. Qed.
Lemma reg_member l : reg l \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_before l : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg l)) (decl_prefix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_after l : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg l)) (decl_suffix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_after l : all (register_outside (reg l)) (drive_suffix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.

End RFLoadImmBindings.

Module RFLoadImmValues.






Lemma initial_known l:RFLoadImmBindings.reg l \in nut_initial_known.
Proof. destruct l;vm_compute;reflexivity. Qed.
Lemma pending_frame l:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(RFLoadImmBindings.reg l))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member.
 exact(nut_pending_targets_disjoint_initial_known _ Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_next {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)l:
 Store.acc(RFLoadImmBindings.reg l)(firrtl.LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(RFLoadImmBindings.next_node l)(ActualRegisterLane.lane_store view)).
Proof.
 have[word[Value Next]]:=ActualRegisterLane.lane_driver_value view(RFLoadImmBindings.reg l)64(RFLoadImmBindings.clock l)(RFLoadImmBindings.decl_prefix l)(RFLoadImmBindings.decl_suffix l)(RFLoadImmBindings.drive_prefix l)(RFLoadImmBindings.drive_suffix l)(RFLoadImmBindings.drive_body l)(RFLoadImmBindings.decl_split l)(RFLoadImmBindings.drive_split l)(RFLoadImmBindings.reg_member l)(RFLoadImmBindings.decl_before l)(RFLoadImmBindings.decl_after l)(RFLoadImmBindings.drive_after l).
 change(Some(Store.acc(RFLoadImmBindings.next_node l)(ActualRegisterLane.lane_store view))=Some word)in Value.
 injection Value as Same. subst word. exact Next.
Qed.
Theorem actual_capture choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)l:
 Store.acc(RFLoadImmBindings.reg l)(ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(RFLoadImmBindings.next_node l)(ActualRegisterLane.lane_store before)).
Proof.
 have Carry:=ActualRegisterLane.lane_current_carry after(RFLoadImmBindings.reg l)64(RFLoadImmBindings.clock l)(RFLoadImmBindings.decl_prefix l)(RFLoadImmBindings.decl_suffix l)(ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.view_root before)(RFLoadImmBindings.decl_split l)(RFLoadImmBindings.decl_after l)(pending_frame l).
 by rewrite Carry actual_next.
Qed.
End RFLoadImmValues.
From NutFixed Require Import RFPortCSRHistory ForwardNodes RFPortLoadHistoryOffset.
Module RFLoadIssue.
Import CSRRead.


Definition held s:=C.fit (Fuint 64) (Store.acc 7570%num s).
Definition fresh s:=C.fit (Fuint 64) (Store.acc 8488%num s).
Lemma drive : hit 7569%num (gate (ref 8924%num) (ref 8923%num) (ref 7570%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma tys : check_wire S.table S.base 8923%num 64 && check_wire S.table S.base 7570%num 64.
Proof. vm_compute. reflexivity. Qed.
Lemma path : chain S.table S.base regs 64 8923%num 8488%num [::16888].
Proof. vm_compute. reflexivity. Qed.
Lemma left : chain S.table S.base regs 64 8356%num 7574%num [::94102].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table S.base dictionary regs R.eval_module.
Lemma step {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1):
 held (lane_store w)=if is_zero (Store.acc 8924%num (lane_store v))
 then held (lane_store v) else fresh (lane_store v).
Proof.
 have Snap:=RFStorage.snapshot v.
 have /andP [L R]:=tys.
 have [_ V]:=read Snap _ _ drive Logic.eq_refl.
 rewrite /gate (T.value_mux64 (ref 8924%num) (ref 8923%num) (ref 7570%num) (C.current_values (view_state v)) (view_types v) (wire Snap _ _ L) (wire Snap _ _ R)) !T.value_ref in V.
 cbn [ref E.type_of_fexpr] in V. rewrite (wire Snap _ _ L) (wire Snap _ _ R) in V.
 change (Store.acc 7569%num (lane_store v)=C.fit (Fuint 64)
   (if is_zero (Store.acc 8924%num (lane_store v)) then Store.acc 7570%num (lane_store v)
    else Store.acc 8923%num (lane_store v))) in V.
 have Edge:=RFLoadImmValues.actual_capture _ _ _ _ _ _ _ _ v w RFLoadImmBindings.Immediate.
 change (Store.acc 7570%num (lane_store w)=C.fit (Fuint 64) (Store.acc 7569%num (lane_store v))) in Edge.
 have H:=path_value Snap _ _ _ _ path.
 change (Store.acc 8923%num (lane_store v)=fresh (lane_store v)) in H.
 rewrite /held Edge V H /fresh !T.fit_idempotent.
 by case: (is_zero (Store.acc 8924%num (lane_store v)));rewrite ?T.fit_idempotent.
Qed.
Lemma history choices initial past origin :
 RFCSRIssue.issued past=Some origin ->
 forall xs states phase sample final (v:edge_view choices phase states sample final),
 logged choices initial xs states past -> held (lane_store v)=fresh origin.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRIssue.issued]. case E:(is_zero (Store.acc 8924%num s)); move=> Q xs states phase sample final v Log;
 have [p [pre [i [w [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;
 subst s; rewrite (step w v) E.
 - exact (IH Q _ _ _ _ _ w Tail).
 - by rewrite -(Some_inj Q).
Qed.
Theorem joint choices initial xs states s past origin :
 logged choices initial xs states (s::past) -> RFCSRIssue.issued past=Some origin ->
 Store.acc 8366%num s=C.fit (Fuint 7) (Store.acc 8936%num origin) /\
 low 3 (Store.acc 7574%num s)=low 3 (Store.acc 8926%num origin) /\
 low 3 (Store.acc 7570%num s)=low 3 (Store.acc 8488%num origin).
Proof.
 move=> Log Issued.
 have [p [pre [i [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst s.
 have K:=RFCSRIssue.history choices initial _ _ Issued _ _ _ _ _ v Tail.
 split; first exact (K RFCSRIssue.G.Func).
 have L:Store.acc 8356%num (lane_store v)=C.fit (Fuint 64) (Store.acc 8926%num origin):=K RFCSRIssue.G.Left.
 have W:=path_value (RFStorage.snapshot v) _ _ _ _ left.
 unfold lane_store in L. rewrite W in L.
 have H:=history choices initial _ _ Issued _ _ _ _ _ v Tail.
 unfold held, fresh in H.
 split.
 - have Cut:=f_equal (low 3) L. rewrite !(RFLoadOffset.small 64 _ Logic.eq_refl) in Cut. exact Cut.
 - have Cut:=f_equal (low 3) H. rewrite !(RFLoadOffset.small 64 _ Logic.eq_refl) in Cut. exact Cut.
Qed.
Print Assumptions joint.
End RFLoadIssue.
