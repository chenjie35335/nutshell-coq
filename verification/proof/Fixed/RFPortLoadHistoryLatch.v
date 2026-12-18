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
Module DUTLoadLatchBindings.



Strategy -100 [nut_pending nut_initial_known].
Inductive lane := ReadData | Address.
Definition reg (l:lane) : VarOrder.T := match l with ReadData=>80448%num|Address=>80459%num end.
Definition width (l:lane) : nat := 64.
Definition clock (l:lane) : VarOrder.T := 80176%num.
Definition next_node (l:lane) : VarOrder.T := match l with ReadData=>80159%num|Address=>80172%num end.
Definition drive_body (l:lane) := @Eref VarOrder.T(next_node l).
Definition decl_position (l:lane) : nat := match l with ReadData=>18056|Address=>17922 end.
Definition decl_prefix (l:lane) := take (decl_position l) lo_module_0_stmts.
Definition decl_suffix (l:lane) := drop (decl_position l).+1 lo_module_0_stmts.
Definition drive_position (l:lane) : nat := match l with ReadData=>18238|Address=>18232 end.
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
Print Assumptions drive_split.
End DUTLoadLatchBindings.

Module DUTLoadLatchValues.






Lemma initial_known l:DUTLoadLatchBindings.reg l \in nut_initial_known.
Proof. destruct l;vm_compute;reflexivity. Qed.
Lemma pending_frame l:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(DUTLoadLatchBindings.reg l))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member.
 exact(nut_pending_targets_disjoint_initial_known _ Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_next {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)l:
 Store.acc(DUTLoadLatchBindings.reg l)(firrtl.LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(DUTLoadLatchBindings.next_node l)(ActualRegisterLane.lane_store view)).
Proof.
 have[word[Value Next]]:=ActualRegisterLane.lane_driver_value view(DUTLoadLatchBindings.reg l)64(DUTLoadLatchBindings.clock l)(DUTLoadLatchBindings.decl_prefix l)(DUTLoadLatchBindings.decl_suffix l)(DUTLoadLatchBindings.drive_prefix l)(DUTLoadLatchBindings.drive_suffix l)(DUTLoadLatchBindings.drive_body l)(DUTLoadLatchBindings.decl_split l)(DUTLoadLatchBindings.drive_split l)(DUTLoadLatchBindings.reg_member l)(DUTLoadLatchBindings.decl_before l)(DUTLoadLatchBindings.decl_after l)(DUTLoadLatchBindings.drive_after l).
 change(Some(Store.acc(DUTLoadLatchBindings.next_node l)(ActualRegisterLane.lane_store view))=Some word)in Value.
 injection Value as Same. subst word. exact Next.
Qed.
Theorem actual_capture choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)l:
 Store.acc(DUTLoadLatchBindings.reg l)(ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(DUTLoadLatchBindings.next_node l)(ActualRegisterLane.lane_store before)).
Proof.
 have Carry:=ActualRegisterLane.lane_current_carry after(DUTLoadLatchBindings.reg l)64(DUTLoadLatchBindings.clock l)(DUTLoadLatchBindings.decl_prefix l)(DUTLoadLatchBindings.decl_suffix l)(ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.view_root before)(DUTLoadLatchBindings.decl_split l)(DUTLoadLatchBindings.decl_after l)(pending_frame l).
 by rewrite Carry actual_next.
Qed.
(* Both registers capture on every real edge. No acceptance, response,
   reset, flush, or completion branch is discarded by this datapath fact. *)
Theorem actual_raw_capture choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80448%num(ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num(ActualRegisterLane.lane_store before)) /\
 Store.acc 80459%num(ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 80172%num(ActualRegisterLane.lane_store before)).
Proof.
 have Data:=actual_capture choices p0 p1 older i0 s0 i1 s1 before after DUTLoadLatchBindings.ReadData.
 have Address:=actual_capture choices p0 p1 older i0 s0 i1 s1 before after DUTLoadLatchBindings.Address.
 change(Store.acc 80448%num(ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 80159%num(ActualRegisterLane.lane_store before)))in Data.
 rewrite(DUTLoadResultRoute.raw_backend before)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Data.
 split;[exact Data|exact Address].
Qed.
Print Assumptions actual_raw_capture.
End DUTLoadLatchValues.
