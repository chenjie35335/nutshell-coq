From Coq Require Import Arith.Wf_nat.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortModeTime CSRPortModeDriver CSRPortModeLogic CSRPortModeRegisters.
From NutFixed Require Import CSRPortModeHistory.

From NutFixed Require Import RFPortJointGuardTraps RFPortJointMedeleg RFPortJointIRQOrigin
 CSRPortEventRequests CSRPortCommandWindow CSRPortCommandAlignment CSRPortModeRetire
 CSRPortModeConditions CSRPortReturnBoundary CSRPortPlainWalk CSRPortPlainOther
 CSRPortLegalBits CSRPortPhysical RFPortJoint RFPortJointCycle.
From NutFixed Require Import RFPortJointMode RFPortJointGuardVisible RFPortJointGuardSwitch
 RFPortJointThree CSRPortTrapPulse CSRPortUnitRetire CSRPortReturnActive CSRPortEventOwnership
 CSRPortPlainIdle CSRPortNoForeign CSRPortPlainWalk CSRPortLog CSRPortSyncControl CSRPortOpcode
 CSRPortGuardPolicy CSRPortGuardIntent CSRPortGuardRoute CSRPortSyncCells CSRPortReserved
 RFPortJointIRQStep CSRPortWritePolicy PCPortRegisters CSRPortUniform CSRPortTransactionSlim CSRPortPlainAccess CSRPortSyncEvents CSRPortFaultCommitted CSRPortGroupWalk CSRPortGroupClose
 CSRPortGuardShapeHistory CSRPortGuardShape CSRPortDelegationShape CSRPortSoftware CSRPortOldBank
 CSRPortPhysicalEvidence CSRPortUniform FixedCSRReadResult CSRPortPCResolvedViews
 CSRPortEventCold CSRPortEventSignal CSRPortTrapHistory CSRPortResetLift CSRPortResetRun.
From NutFixed Require LatestBoolSources.
Module RFJointEventUses.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Definition uses (_:F.invalid_choices) a p s t u x y:=
 CSRPortEventRequests.CSRPortEventRequests.aligned a p s t u x y /\
 CSRPortEventOwnership.CSRPortEventOwnership.active_form a p s t u x y /\
 CSRPortCommandWindow.CSRPortCommandWindow.instruction a p s t u x y.
Section Use.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)).
Hypothesis Ev:windows choices inputs (uses choices).
Lemma aligned:windows choices inputs CSRPortEventRequests.CSRPortEventRequests.aligned.
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 have X:=Ev _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB. exact (proj1 X).
Qed.
Lemma ownership:windows choices inputs CSRPortEventOwnership.CSRPortEventOwnership.active_form.
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 have X:=Ev _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB. exact (proj1 (proj2 X)).
Qed.
Lemma instruction:windows choices inputs CSRPortCommandWindow.CSRPortCommandWindow.instruction.
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 have X:=Ev _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB. exact (proj2 (proj2 X)).
Qed.
End Use.
Import ProtocolRun RFJointIRQOrigin RFJointIRQClosure.
Section Actual.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution) (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (uses choices).
Hypothesis Short:windows choices inputs (fun start path _ _ final _ _=>before choices accept start path final).
Hypothesis Modes:windows choices inputs (mode choices accept).
Import RFPortObservation.
Theorem actual start xs final rest y w x past :
 initial_run choices inputs start ->samples inputs=xs++rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 decoded accept y w x past.
Proof.
 move=> Init Full Log.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Full Log.
 subst x w y.
 have [Translation Active]:=ownership _ _ Events
   _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
 split.
 - move=> Other. apply (CSRPortPlainIdle.CSRPortPlainIdle.idle (PCPortRegisters.PCPortRegisters.snap v)).
   exact (CSRPortNoForeign.CSRPortNoForeign.inactive v wv uv inputs result start p rest
     Run Along Init Seq Exec Ew Translation Other).
 move=> f Fetch.
 have NZ:Store.acc 8366%num (lane_store v)<>zeros 7 by rewrite (Active f Fetch);destruct f;discriminate.
 have [Bound [At _]]:=CSRPortPlainWalk.CSRPortPlainWalk.timing _ _ _ _ _ _ Run Seq.
 have [Frame [Aligned Packet]]:=packed_frame v wv uv inputs result _ start p f
   Run Init Exec Bound At Ev Ew Eu Fetch NZ.
 have Prev:=Short _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
 have Rel:=Modes _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu Prev (proj1 Fetch).
 refine (conj Packet (conj Frame (conj Aligned (conj Rel _)))).
 move=> _. split.
 - have H:=RFJointMode.startup _ _ _ Run.
   rewrite Full in H. have Prior:RFJointMode.high xs.
   { destruct xs;first exact Logic.I. exact H. }
   exact (proj2 (proj1 (RFJointMode.history _ _ _ _ _ _ Init Log Prior)) ltac:(discriminate)).
 have D:=RFObservation.append _ _ _ _ _ c final _ Tail ltac:(by rewrite !size_rcons) (view_root uv).
 exact (Prev _ _ D).
Qed.
End Actual.
End RFJointEventUses.
Import RFPortObservation RFPortRun.
Module RFJointDelegated.
Import RFJointMedelegCausal.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ProtocolRun CSRPortOpcode.CSRPortOpcode
 CSRPortData.CSRPortData CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardIntent.Instructions
 CSRPortSyncCells.CSRPortSyncCells CSRPortReserved.CSRPortReserved RFJointMedelegHistory.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation history:=RFJointMedeleg.issue.
Section Reduction.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution)
 (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Valid:RFJoint.proved accept.
Hypothesis Events:windows choices inputs (RFJointEventUses.uses choices).
Hypothesis Earlier:windows choices inputs (fun start path _ _ final _ _=>
 RFJointIRQClosure.before choices accept start path final).
Hypothesis Modes:windows choices inputs (RFJointIRQClosure.mode choices accept).

Lemma next:windows choices inputs
 (CSRPortGroupClose.CSRPortGroupClose.need history invGuard choices accept).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Short Prior.
 pose x:=lane_store v. pose y:=lane_store u.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Seq:samples inputs=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Cut !cat_rcons.

 have [Inactive Decode]:=RFJointEventUses.actual choices inputs result accept Run Along Events Earlier Modes
   _ _ _ _ _ _ _ _ Init Seq D.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 case:(CSRPortPlainIdle.CSRPortPlainIdle.classify y)=>[Off|[f Fetch]].
 - exact (blocked x y (Inactive Off) (CSRPortSyncEvents.CSRPortSyncEvents.unrelated _ Off)).
 have [Packet [Frame [[Same [Len Width]] [Priv Allowed]]]]:=Decode f Fetch.
 case Hit:(CSRPortWritePolicy.CSRPortWritePolicy.hit y 770);last exact (foreign SU x f Fetch Width Len Same Hit).
 case Bad:(CSRPortLegalBits.CSRPortLegalBits.denied y).
 - have [_ [_ [_ [_ [Wide _]]]]]:=Frame.
   have [Off Closed]:=CSRPortSoftware.CSRPortSoftware.denied_inputs SV SU f
      (RFJointIRQStep.actions v EX) Fetch Same Wide Priv Bad.
   exact (blocked x y (or_intror Off) (or_intror Closed)).
 have [Mode EarlierGPR]:=Allowed Bad.
 have Sel:List.In 770 addresses by unfold addresses;cbn [List.In];repeat first [left;reflexivity|right].
 have Selected:selected y:=ex_intro _ 770 (conj Sel Hit).
 have Addr:Store.acc 19671%num y=CSRPortUniform.CSRPortUniform.addr CSRPortUniform.CSRPortUniform.UMedeleg:=
   CSRPortPlainAccess.CSRPortPlainAccess.selected_address y 770 Len Hit.
 have L:=RFJointMedeleg.linked_cell v w u (proj1 Prior) WB.
 have DX:=CSRPortUniform.CSRPortUniform.dut SV CSRPortUniform.CSRPortUniform.UMedeleg.
 have RY:=CSRPortUniform.CSRPortUniform.reference SU CSRPortUniform.CSRPortUniform.UMedeleg.
 have Full:CSRPortOldBank.CSRPortOldBank.old x (Store.acc 19671%num y) =
   FixedCSRReadResult.FixedCSRReadResult.visible y (Store.acc 19671%num y).
 { rewrite Addr. exact (Logic.eq_trans DX (Logic.eq_sym (Logic.eq_trans RY L))). }
 have OldReg:CSRPortOldBank.CSRPortOldBank.prior x y f by destruct f;try exact Logic.I;exact Full.
 have GPR:=source accept Valid _ _ _ _ _ _ _ _ _ f Init D EarlierGPR
    (RFJointIRQOrigin.operand_source Run Init Seq D f Fetch Packet).
 have Compressed:=RFJointGuardSwitch.misa Run Init Seq D.
 have Read:=old_read SV SU f Selected Same Mode Compressed GPR OldReg.
 have Match:=CSRPortTransactionSlim.CSRPortTransactionSlim.transaction v w u f
    (RFJointIRQStep.actions v EX) (RFJointIRQStep.actions u WB) Fetch Packet Read.
 have [Writable Ordinary]:=supported 770 Sel.
 have Armed:=CSRPortSoftware.CSRPortSoftware.normal SU x f 770 Frame Match Priv Bad Writable Ordinary.
 have Hold:=CSRPortPhysicalEvidence.CSRPortPhysicalEvidence.unmasked_dut v
   CSRPortUniform.CSRPortUniform.UMedeleg (Logic.eq_trans Same Addr).
 have Keep:=CSRPortSoftware.CSRPortSoftware.passive x y f 770 76591%num Frame Read (fun _ _=>Hold).
 have Ref:=proj2 (proj2 (CSRPortGuardShapeHistory.CSRPortGuardShapeHistory.actual v w u _ start xs Init Trace EX Mid WB)).
 have Link:Store.acc 21023%num y=read x 76591%num:=Logic.eq_trans
    (CSRPortPhysical.CSRPortPhysical.current SU CSRPortPhysical.CSRPortPhysical.RMedeleg) L.
 have Shape:=eq_ind _ (CSRPortGuardShape.CSRPortGuardShape.shape exc_mask) Ref _ Link.
 have [E0 E1]:=CSRPortDelegationShape.CSRPortDelegationShape.exception (Store.acc 76591%num x) _ Shape Ref.
 have Limits:limits x y f 770 76591%num EXC 21023%num.
 { unfold limits. move=> _. case:(CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y);first exact (E1 _). exact E0. }
 have No:=CSRPortFaultCommitted.CSRPortFaultCommitted.regular SU f Fetch
    (CSRPortSyncControl.CSRPortSyncControl.legal y f Selected Len Bad).
 have Align:=RFJointEventUses.aligned _ _ Events _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 have Clear:active x 77895%num=false.
 { have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.transfer v w u Align.
   change (active x 77895%num=(active y 11610%num && active y 19315%num)) in Pulse. by rewrite Pulse No andbF. }
 exact (GuardCells.slot x y f 770 76591%num EXC 21023%num medeleg_issue medeleg_reference
    (fun z H Clear0=>CSRPortGuardRoute.CSRPortGuardRoute.medeleg_ref z f (proj1 H) Clear0 (proj2 H))
    (CSRPortGuardRoute.CSRPortGuardRoute.medeleg_dut x y)
    Fetch (conj Same (conj Len Width)) Clear No Armed Keep Limits).
Qed.

Lemma antecedent:windows choices inputs (fun _ _ s0 s1 _ _ _=>invGuard (Some s0) s1).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 have Short:=Earlier _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 exact (CSRPortGroupClose.CSRPortGroupClose.before history invGuard idle nextGuard choices accept inputs result
    Run next _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Short).
Qed.
Theorem delegation:windows choices inputs RFJointGuardSwitch.needed.
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Live Trap NonM.
 have Prior:=antecedent _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 have Link:=RFJointMedeleg.linked_cell v w u (proj1 Prior) WB.
 have Cur:=CSRPortPhysical.CSRPortPhysical.current (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u)
   CSRPortPhysical.CSRPortPhysical.RMedeleg.
 have Equal:Store.acc 21023%num (lane_store u)=norm (Store.acc 76591%num (lane_store v)):=Logic.eq_trans Cur Link.
 by rewrite Equal.
Qed.
Lemma requests:windows choices inputs (CSRPortGroupWalk.CSRPortGroupWalk.check history).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 exact (next _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB
   (Earlier _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB)
   (antecedent _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB)).
Qed.
Import CSRPortResetFacts.CSRPortResetFacts.
Theorem row30:
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := CSRPortResetRun.CSRPortResetRun.empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_57_30.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_30_enable lo_assert_30_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_medeleg (9997%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.

   have Req:=CSRPortGroupWalk.CSRPortGroupWalk.walk history idle choices inputs result Run Positive requests.
   exact (RFJointMedeleg.assertion30 choices inputs result Run Along
     (CSRPortResetLift.CSRPortResetLift.restore history RFJointMedeleg.source_gates restore_gate choices inputs result Run Positive Req)).
Qed.
End Reduction.
End RFJointDelegated.
Module RFJointGuardWithUses.
Import RFJointGuardTraps.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPCPulse.CSRPortPCPulse
 CSRPortData.CSRPortData RFJointGuardLedger RFJointGuardSwitch.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation ctrl:=CSRPortSyncControl.CSRPortSyncControl.control.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Section Reduction.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution)
 (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Valid:RFJoint.proved accept.
Hypothesis Events:windows choices inputs (RFJointEventUses.uses choices).
Hypothesis Earlier:windows choices inputs (fun start path _ _ final _ _=>
 RFJointIRQClosure.before choices accept start path final).
Hypothesis Modes:windows choices inputs (RFJointIRQClosure.mode choices accept).

Hypothesis Row77:checks choices inputs.
Lemma control:windows choices inputs (fun _ _ _ _ _ x y=>ctrl x y).
Proof.
 move=> start prefix a j k rest older s0 s1 s2 v w u Init Split Exec EX Mid WB.
 pose x:=lane_store v. pose y:=lane_store u.
 have Align:=RFJointEventUses.aligned _ _ Events
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have [Warm [_ [_ [Trap Decision]]]]:=CSRPortEventCold.CSRPortEventCold.actual
   _ _ _ Run _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have [Active NoIRQ]:=Trap Align.
 have XL:=CSRPortTrapHistory.CSRPortTrapHistory.actual _ _ _ Run
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Prev:=Earlier _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Mode:=Modes _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB Prev.
 have D:=RFJointDelegated.delegation choices inputs result accept Run Along Valid Events Earlier Modes _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Match:=proj1 (RFJointGuardTraps.exact_traps choices inputs result Run Along) Row77
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 change (active x 77895%num=(active y 11610%num && active y 19315%num)) in Active.
 change (ctrl x y).
 split.
 - case Live:(active y 11610%num);last first.
   { left. split;first by rewrite Active Live. by rewrite Live. }
   case Fault:(active y 19315%num);last first.
   { left. split;first by rewrite Active Fault andbF. exact (fun _=>Fault). }
   right. split;first exact (Warm Live). split;first exact Live.
   have Same:=destination SV SU Align (NoIRQ Live) Live (Mode Live) (D Live Fault).
   have Sel:=Logic.eq_trans Same (CSRPortEventSignal.CSRPortEventSignal.delegated y (XL Live Fault)).
   have Actual:active x 77895%num=true by rewrite Active Live Fault.
   have Raised:=Logic.eq_trans (Logic.eq_sym Decision) Fault.
   exact (conj (proj1 Align Live) (conj (NoIRQ Live) (conj Actual
      (conj Raised (conj Sel (conj (XL Live Fault) (Match Live Fault))))))).
 move=> f Fetch Allowed.
 have Good:active y 19315%num=false:=CSRPortFaultCommitted.CSRPortFaultCommitted.regular SU f Fetch Allowed.
 split;first by rewrite Active Good andbF. exact (fun _=>Good).
Qed.
Import RFPortJointWindow.
Lemma inductive_bit b i start:ProtocolRun.initial_run choices inputs start ->
 i<64 ->i<>offset b ->
 forall stores xs final rest,RFObservation.logged choices start xs final stores ->
 samples inputs=xs++rest ->covered b i stores.
Proof.
 move=> Init N Other. elim=>[|y stores IH] xs final rest Log At;first reflexivity.
 destruct stores as [|w [|x past]].
 - exact (cold Init _ _ _ _ _ Log Logic.eq_refl).
 - exact (cold Init _ _ _ _ _ Log Logic.eq_refl).
 have [p [prev [a [u [Before [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=p++a::rest by rewrite At Y cat_rcons.
 have Prior:=IH p prev (a::rest) Before Split.
 have Decode:=RFJointEventUses.actual choices inputs result accept Run Along Events Earlier Modes
    _ _ _ _ _ _ _ _ Init At Log.
 have Ctrl:ctrl x y.
 { have [pre [s [r [s0 [m [s1 [k [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
     RFJointThree.window _ _ _ _ _ _ _ _ _ _ At Log.
   subst x w y. exact (control _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu). }
 exact (step Run Init At Log _ Valid b i N Other Decode Ctrl Prior).
Qed.
Theorem reduce b:
 CheckerRows.CheckerRows.property (line b) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <->RFJointGuardSwitch.only_mask choices inputs result b.
Proof.
 refine (iff_trans (run_iff b _ _ _ Run) _).
 split;move=> Rows start stores state Init Log Root On.
 - exact (necessary b stores (Rows start stores state Init Log Root On)).
 move=> i N.
 apply (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)).
 case:(boolP (i==offset b))=>[/eqP ->|Other].
 - have Last:=proj2 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)
     (Rows start stores state Init Log Root On).
   rewrite Last. elim:(samples_at_output stores)=>[|entry tail IH];first reflexivity.
   cbn [LatestVisibleWrite.latest]. by rewrite raw_reference IH.
 rewrite -(dut_bit _ _ _ N) -(ref_output _ _ _ N).
 exact (inductive_bit b i start Init N (fun E=>negP Other (introT eqP E))
     _ _ _ [::] Log (Logic.eq_sym (cats0 _))).
Qed.

End Reduction.
Section Joint.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution)
 (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Valid:RFJoint.proved accept.
Hypothesis Events:windows choices inputs (RFJointEventUses.uses choices).
Hypothesis Earlier:windows choices inputs (fun start path _ _ final _ _=>
 RFJointIRQClosure.before choices accept start path final).
Hypothesis Modes:windows choices inputs (RFJointIRQClosure.mode choices accept).
(* Trap observations are original row 77 on actual prefixes and are
   retained on both sides. Only the Guard rows are evaluated at the end. *)
Theorem joint:
 (checks choices inputs /\
  lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result))
 <-> (checks choices inputs /\ RFJointGuardMaskLast.scope false choices inputs result /\
     RFJointGuardMaskLast.scope true choices inputs result).
Proof.
 have M PC b:=iff_trans (reduce choices inputs result accept Run Along Valid Events Earlier Modes PC b)
     (RFJointGuardMaskLast.equivalent b choices inputs result).
 split;move=> [PC [E T]].
 - exact (conj PC (conj (proj1 (M PC false) E) (proj1 (M PC true) T))).
 exact (conj PC (conj (proj2 (M PC false) E) (proj2 (M PC true) T))).
Qed.
End Joint.
End RFJointGuardWithUses.
Module RFJointEarlierWithUses.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples RFJointGuardEarlier.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Section All.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq (seq bool))) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (RFJointEventUses.uses choices).
Hypothesis Mode:modes choices inputs.
Theorem joint:
 (previous choices inputs /\ RFJointGuardTraps.checks choices inputs /\
  lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result))
 <-> (previous choices inputs /\ RFJointGuardTraps.checks choices inputs /\
      RFJointGuardMaskLast.scope false choices inputs result /\
      RFJointGuardMaskLast.scope true choices inputs result).
Proof.
 split.
 - move=> [Old [PC [_ Both]]]. split;first exact Old.
   exact (proj1 (RFJointGuardWithUses.joint choices inputs result accept Run Along proved Events
      (earlier choices inputs result Run Along Old) (RFJointGuardEarlier.privileges choices inputs Mode)) (conj PC Both)).
 move=> [Old [PC Masks]].
 have Past:=earlier choices inputs result Run Along Old.
 have Both:=proj2 (RFJointGuardWithUses.joint choices inputs result accept Run Along proved Events Past (RFJointGuardEarlier.privileges choices inputs Mode)) (conj PC Masks).
 have Row:=RFJointDelegated.row30 choices inputs result accept Run Along proved Events Past (RFJointGuardEarlier.privileges choices inputs Mode).
 exact (conj Old (conj PC (conj Row (proj2 Both)))).
Qed.
End All.
End RFJointEarlierWithUses.
Module RFJointGuardMode.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic
 CSRPortModeHistory.CSRPortModeHistory CSRPortReturnBoundary.CSRPortReturnBoundary.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation modes:=RFJointGuardEarlier.modes.
Local Notation previous:=RFJointGuardEarlier.previous.
Local Notation events:=RFJointEventUses.uses.
Local Notation relation_mode:=CSRPortLegalBits.CSRPortLegalBits.privilege_prior.
(* Only a committed nonfaulting return consumes these bits.  At the
   last edge, its new mode cannot feed an older control or this update. *)
Definition restored x y:=
 active x 76042%num=false ->active y 11610%num=true ->active y 19315%num=false ->
 (CSRPortPlainOther.CSRPortPlainOther.unrelated y \/ Store.acc 8366%num x=zeros 7) ->
 if machine y then mpp (Store.acc 76599%num x)=mpp (Store.acc 21061%num y)
 else if supervisor y then spp (Store.acc 76599%num x)=spp (Store.acc 21061%num y)
 else True.
Definition returns choices inputs:= windows choices inputs (fun _ path _ _ _ x y=>
 size path<size (samples inputs) -> restored x y).
Lemma project choices inputs small rest check:
 samples inputs=cat (samples small) rest ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 windows choices inputs check ->windows choices small check.
Proof.
 move=> Cut Init W start xs a b c t prev s0 s1 s2 v w u First Parts History EX Mid WB.
 refine (W start xs a b c (cat t rest) prev s0 s1 s2 v w u
   (proj1 (Init start) First) _ History EX Mid WB).
 by rewrite Cut Parts -catA.
Qed.
Lemma cut_gprs choices inputs small rest:
 samples inputs=cat (samples small) rest ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 previous choices inputs ->previous choices small.
Proof.
 move=> Cut First G tiny out j tail Run Along Split Initial.
 refine (G _ _ j (cat tail rest) Run Along _ _).
 - by rewrite Cut Split -catA.
 move=> s. exact (iff_trans (Initial s) (First s)).
Qed.
Lemma bound inputs xs i j k tail:
 samples inputs=cat xs (i::j::k::tail) ->
 size (rcons (rcons (rcons xs i) j) k)<=size (samples inputs).
Proof.
 move=> Cut. have Span:samples inputs=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Cut !cat_rcons.
 by rewrite Span mathcomp.ssreflect.seq.size_cat leq_addr.
Qed.
Lemma cut_restored choices inputs small last rest:
 samples inputs=cat (samples small) (last::rest) ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 returns choices inputs ->
 windows choices small (fun _ _ _ _ _ x y=>restored x y).
Proof.
 move=> Cut First Old start xs i j k tail prev s0 s1 s2 v w u Init Split History EX Mid WB.
 have X:=project choices inputs small (last::rest) _ Cut First Old _ _ _ _ _ _ _ _ _ _ v w u Init Split History EX Mid WB.
 apply X. apply (leq_ltn_trans (bound _ _ _ _ _ _ Split)).
 rewrite Cut mathcomp.ssreflect.seq.size_cat.
 change (size (samples small)<size (samples small)+(size rest).+1).
 by rewrite addnS ltnS leq_addr.
Qed.
Section Update.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis GPR:previous choices inputs.
Hypothesis Events:windows choices inputs (events choices).
Hypothesis Old:modes choices inputs.
Hypothesis Bits:windows choices inputs (fun _ _ _ _ _ x y=>restored x y).
Lemma update:windows choices inputs invariant.
Proof.
 apply (CSRPortModeConditions.CSRPortModeConditions.walk _ _ _ Run).
 apply (CSRPortModeRetire.CSRPortModeRetire.controls _ _ _ Run).
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Clear.
 have Align:=RFJointEventUses.aligned _ _ Events
     _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 split;first exact Align. split.
 - move=> Live Fault.
   have Ready:=RFJointDelegated.antecedent choices inputs result RFJointGuardEarlier.accept
      Run Along RFJointGuardEarlier.proved Events (RFJointGuardEarlier.earlier choices inputs result Run Along GPR)
      (RFJointGuardEarlier.privileges choices inputs Old)
      _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
   have Link:=RFJointMedeleg.linked_cell v w u (proj1 Ready) WB.
   have Cur:=CSRPortPhysical.CSRPortPhysical.current (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u)
      CSRPortPhysical.CSRPortPhysical.RMedeleg.
   exact (Logic.eq_sym (Logic.eq_trans Cur Link)).
 move=> Live Normal Issued.
 have Cmd:=RFJointEventUses.instruction _ _ Events
     _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Live Normal.
 have Saved:=Bits _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Clear Live Normal Issued.
 unfold packet. unfold CSRPortCommandAlignment.CSRPortCommandAlignment.instruction in Cmd.
 case:(machine (lane_store u)) in Cmd Saved |- *.
 - exact (conj (proj1 Cmd) (conj (proj2 Cmd) Saved)).
 case:(supervisor (lane_store u)) in Cmd Saved |- *;last exact Cmd.
 exact (conj (proj1 Cmd) (conj (proj2 Cmd) Saved)).
Qed.
End Update.
Definition limited choices inputs n := windows choices inputs (fun _ path _ _ _ x y=>
 size path<=n ->active y 11610%num=true ->relation_mode x y).
Section Walk.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis GPR:previous choices inputs.
Hypothesis Events:windows choices inputs (events choices).
Hypothesis Bits:returns choices inputs.
Lemma shorter n small tail:
 samples inputs=cat (samples small) tail ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 size (samples small)<=n ->limited choices inputs n -> modes choices small.
Proof.
 move=> Cut First Len Old start xs i j k rest prev s0 s1 s2 v w u Init Split Trace EX Mid WB.
 exact (project _ _ _ _ _ Cut First Old _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB
    (leq_trans (bound _ _ _ _ _ _ Split) Len)).
Qed.
Lemma bounded n:limited choices inputs n.
Proof.
 elim:n=>[|n IH].
 - move=> start xs i j k rest prev s0 s1 s2 v w u Init Split Trace EX Mid WB Bound.
   rewrite size_rcons in Bound. discriminate Bound.
 move=> start xs. case/lastP:xs=>[|xs h].
 - move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Bound Live.
   change (Some start=Some older) in Trace. have Eq:=Some_inj Trace. subst older.
   have [_ Cold]:=startup v w u _ Init EX Mid. by rewrite Cold in Live.
 - rewrite !size_rcons.
   move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Bound Live.
   unfold ProtocolRun.execute in Trace. rewrite -cats1 LoFormalCircuit.LoFormalCircuit.execute_samples_append add0n in Trace.
   case Pre:(LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num xs start)=>[before|] in Trace;last discriminate.
   cbn [LoFormalCircuit.LoFormalCircuit.execute_samples] in Trace.
   case Ev:(LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before h false)=>[next|] in Trace;last discriminate.
   change (Some next=Some older) in Trace. have Eq:=Some_inj Trace. subst next.
   have [p _]:=successful_edge_view _ _ _ _ _ Ev.
   have Was:samples inputs=cat xs (h::i0::i1::i2::rest).
   { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }

   pose path:=rcons (rcons (rcons xs h) i0) i1.
   have Cut:samples inputs=cat path (i2::rest) by rewrite /path !cat_rcons.
   have NE:path<>[::].
   { move=> E. have Q:=f_equal (@size C.sample) E. rewrite /path size_rcons in Q. discriminate Q. }
   have [small [ret [Tiny [Legal [EqS First]]]]]:=RFJointTrapCut.prefix _ _ _ _ _ Run Along Cut NE.
   have Crop:samples inputs=cat (samples small) (i2::rest) by rewrite EqS.
   have Len:size (samples small)<=n.
   { rewrite EqS /path !size_rcons. move:Bound. by rewrite !size_rcons ltnS. }
   have Previous:=shorter _ _ _ Crop First Len IH.
   have Prior:=update choices small ret Tiny Legal (cut_gprs _ _ _ _ Crop First GPR)
     (project _ _ _ _ _ Crop First Events) Previous (cut_restored _ _ _ _ _ Crop First Bits).
   have End:samples small=cat xs (h::i0::i1::[::]) by rewrite EqS /path -!cats1 -!mathcomp.ssreflect.seq.catA.
   have [_ Val]:=Prior _ _ _ _ _ _ _ _ _ _ p v w (proj2 (First start) Init) End Pre Ev EX Mid.
   change (relation (lane_store v) (lane_store u)).
   by rewrite /relation (carry_dut p v) (carry_ref w u).
Qed.
Theorem mode:modes choices inputs.
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Split Trace EX Mid WB.
 exact (bounded _ _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB (bound _ _ _ _ _ _ Split)).
Qed.
End Walk.
End RFJointGuardMode.
From NutFixed Require Import RFPortJointStatusCarry CSRPortResetRun RFPortJointActive RFPortJointThree
 RFPortJointWindow RFPortJointPC RFPortRun RFPortObservation RFPortProduct
 CSRPortPCResolved CSRPortPCPulse CSRPortPCClock CSRPortResetType ForwardNodes
 CSRPortStatusPorts CSRPortWindow CSRPortTrapPulse CSRPortUnitRetire CSRPortReturnActive
 CSRPortEventOwnership CSRPortPlainIdle CSRPortNoForeign CSRPortPlainWalk CSRPortLog.
Module RFJointModeStatus.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic CSRPortData.CSRPortData
 CSRPortReturnActive.CSRPortReturnActive CSRPortReturnBoundary.CSRPortReturnBoundary RFJointStatusCarry RFObservation.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation events:=RFJointEventUses.uses.
Lemma compare_gate:S.lookup 10015%num S.table=Some true.
Proof. vm_compute. reflexivity. Qed.
Lemma gate_cast: ForwardNodes.CSRRead.hit 10544%num
 (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T 9944%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma gate_body: ForwardNodes.CSRRead.hit 10015%num
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 10544%num) (@Econst VarOrder.T (Fuint 1) [::false])).
Proof. vm_compute. reflexivity. Qed.
Lemma clock_wire:check_wire S.table S.base 9944%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma clock_path:CheckerWiring.chain S.table S.base CheckerWiring.regs 1 10444%num 9944%num [::92073].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* IMCPC45ObservedFormatBoundary.enable_value with the current guard
   IDs and the canonical type table used by all_instances. *)
Lemma enable_value (s:Store.t) (valid reset_clear:bool):
 Store.acc 9959%num s=[::valid] -> Store.acc 10015%num s=[::reset_clear] ->
 C.value lo_assert_39_enable s S.canonical=[::valid&&reset_clear].
Proof.
 move=> Valid Reset.
 have TV:TE.vtyp 9959%num S.canonical=Fuint 1:=CSRPortResetType.CSRPortResetType.commit_type.
 have TR:=S.predicate_type _ compare_gate.
 rewrite /lo_assert_39_enable !value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 cbn[LoFirrtl.type_of_fexpr]. rewrite TV TR Valid Reset.
 by destruct valid,reset_clear.
Qed.
Lemma checked_enable_type (types:TE.env):
 TE.vtyp 9959%num types=Fuint 1 -> TE.vtyp 10015%num types=Fuint 1 ->
 L.type_of_fexpr lo_assert_39_enable types=Fuint 1.
Proof. move=> TV TR. cbn [lo_assert_39_enable L.type_of_fexpr]. rewrite TV TR. reflexivity. Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma live:
 Store.acc 10444%num s=[::false] ->
 ~~is_zero (Store.acc 9959%num s)=true ->
 CheckerRows.CheckerRows.enabled CSR_mstatus choices phase st.
Proof.
 move=> Cold Hit.
 have [T V]:=ForwardNodes.CSRRead.read snap _ _ gate_cast Logic.eq_refl.
 cbn [L.type_of_fexpr] in T,V. rewrite (CheckerRows.CheckerRows.wire snap _ _ clock_wire) in T V.
 change (TE.vtyp 10544%num te=Fuint 1) in T.
 change (Store.acc 10544%num s=C.fit (Fuint 1) (Store.acc 9944%num s)) in V.
 rewrite (path_value snap _ _ _ _ clock_path) in Cold.
 have [_ Gate]:=ForwardNodes.CSRRead.read snap _ _ gate_body Logic.eq_refl.
 rewrite value_binary value_ref value_literal in Gate. cbn [L.type_of_fexpr] in Gate.
 rewrite T V Cold in Gate.
 change (Store.acc 10015%num s=[::true]) in Gate.
 have [_ [word [_ Eq]]]:=S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_91716 ltac:(do 7 right;by left)).
 change (Store.acc 9959%num s=C.fit (L.type_of_fexpr
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 9943%num) (@Econst VarOrder.T (Fuint 1) [::true])) te) word) in Eq.
 cbn [L.type_of_fexpr] in Eq.
 rewrite (CheckerRows.CheckerRows.wire snap _ _ CSRPortCursorBase.CSRPortCursorBase.enable_wire) in Eq.
 change (Store.acc 9959%num s=C.fit (Fuint 1) word) in Eq.
 have [b B]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit word.
 rewrite B in Eq. rewrite Eq in Hit.
 have Go:Store.acc 9959%num s=[::true] by rewrite Eq;move:Hit;destruct b.
 apply (proj2 (P.invalid_free_expr_true_iff_legacy choices phase [::] (F.PropertyEnable 39)
   lo_module_0_ports lo_module_0_stmts lo_assert_39_enable st Logic.eq_refl)).
 change (L.type_of_fexpr lo_assert_39_enable S.canonical=Fuint 1 /\
         C.value lo_assert_39_enable s S.canonical=[::true]).
 have Commit:TE.vtyp 9959%num S.canonical=Fuint 1:=CSRPortResetType.CSRPortResetType.commit_type.
 have G:=S.predicate_type _ compare_gate.
 split;last exact (enable_value _ _ _ Go Gate).
 exact (checked_enable_type S.canonical Commit G).
Qed.

End Snap.
Lemma current choices inputs result start u w past:
 generated_lo_run choices inputs=Some result ->
 logged choices start (samples inputs) (C.final_state result) (u::w::past) ->
 RFJointActive.valid u ->exists st,C.state_at [::] (C.final_state result)=Some st /\
 CheckerRows.CheckerRows.enabled CSR_mstatus choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) st.
Proof.
 move=> Run Log Live.
 have [p [prev [i [uv [Tail [U [P Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [_ [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have Cut:samples inputs=cat p [::i] by rewrite P cats1.
 have Root:=view_root uv.
 have [st [te Snap]]:=S.observed choices inputs result Run.
 rewrite (S.root Snap) in Root. have H:=Some_inj Root. subst st.
 subst u w. have Fired:=Logic.eq_trans (Logic.eq_sym (proj1 (pulse wv uv))) (negbT Live).
 have Enable:=Logic.eq_trans (proj2 (pulse wv uv)) Fired.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset uv _ _ p [::] Run Cut Eval.
 have Nonempty:(size p==0)=false by rewrite (RFJointPC.length _ _ _ _ _ Tail).
 rewrite Nonempty in Reset.
 have Cold:Store.acc 10444%num (lane_store uv)=[::false].
 { unfold lane_store in Reset |- *. rewrite (path_value Snap _ _ _ _ CSRPortCursorBase.CSRPortCursorBase.master) Reset.
   reflexivity. }
 exists (view_state uv). exact (conj (S.root Snap) (live Snap Cold Enable)).
Qed.
(* A prior status row is relevant only at the most recent commit before
   a non-faulting xRET whose effect can still reach a later window. *)
(* The previous row is consumed through precisely one status field. *)
Definition field (m:bool) value:=if m then mpp value else spp value.
Lemma empty_list (p:seq C.sample):size p=0 ->p=[::].
Proof. by case:p. Qed.
Lemma shorten a b:a.+2=b.+2 -> a=b.
Proof. move=> E. injection E. exact (fun Q=>Q). Qed.
Lemma field_norm m v:field m (norm v)=field m v.
Proof. destruct m;rewrite /field /mpp /spp twice;reflexivity. Qed.
Inductive demanded choices inputs:bool->seq Store.t->Prop:=
| use_return start path states y w x past tail:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat path tail ->size path<size (samples inputs) ->
 logged choices start path states (y::w::x::past) ->
 active x 76042%num=false ->active y 11610%num=true ->active y 19315%num=false ->
 (machine y || supervisor y)=true ->demanded choices inputs (machine y) (w::x::past)
| idle_gap m w stores:
 active w 11610%num=false ->demanded choices inputs m (w::stores) ->demanded choices inputs m stores.
Lemma projected x y:
 ((machine y || supervisor y)=true ->field (machine y) x=field (machine y) (Store.acc 21061%num y)) ->
 if machine y then mpp x=mpp (Store.acc 21061%num y)
 else if supervisor y then spp x=spp (Store.acc 21061%num y)
 else True.
Proof.
 move=> E. case:(machine y) in E |- *;first exact (E Logic.eq_refl).
 case:(supervisor y) in E |- *;last exact Logic.I. exact (E Logic.eq_refl).
Qed.
Definition previous39 choices inputs:=forall small ret j rest,
 generated_lo_run choices small=Some ret ->lo_assumptions_along choices small ->
 samples inputs=cat (samples small) (j::rest) ->
 (forall base, ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 forall start top past m,ProtocolRun.initial_run choices small start ->
 logged choices start (samples small) (C.final_state ret) (top::past) ->
 active top 11610%num=true ->demanded choices inputs m (top::past) ->
 property CSR_mstatus choices (LoFormalCircuit.LoFormalCircuit.observation_phase small) (C.final_state ret).
Definition previous_bits choices inputs:=forall start xs final w x z past j rest m,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs (j::rest) ->logged choices start xs final (w::x::z::past) ->
 demanded choices inputs m (w::x::z::past) ->active w 11610%num=true ->
 field m (core (z::past))=field m (visible (w::x::z::past)).
Section Derive.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (events choices).
Hypothesis Status:previous_bits choices inputs.
Lemma quiet_edge:windows choices inputs (fun _ _ _ _ _ x y=>
 active x 76042%num=false ->active y 11610%num=false ->silent x).
Proof.
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Clear Live.
 have Align:=RFJointEventUses.aligned _ _ Events
    _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.transfer v w u Align.
 rewrite Live in Pulse. split;first exact Pulse.
 have [Translation _]:=RFJointEventUses.ownership _ _ Events
    _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have Off:=CSRPortPlainIdle.CSRPortPlainIdle.idle (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v)
   (CSRPortNoForeign.CSRPortNoForeign.inactive v w u inputs result start xs rest Run Along Init
      Split Trace Mid Translation (or_introl Live)).
 have Zero:is_zero (Store.acc 79019%num (lane_store v))=true.
 { case:Off=>[T|Z];last exact Z. by rewrite Clear in T. }
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have No:idle (lane_store v).
 { apply (quiet SV).
 have MidSample:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs = cat (rcons xs i0) (i1::i2::rest).
 { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
 have [Next [MidAt _]]:=CSRPortPlainWalk.CSRPortPlainWalk.timing _ _ _ _ _ _ Run MidSample.
 have Low:C.lookup 2%num i1=Some [::false].
 { rewrite MidAt. have L:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Next.
   rewrite size_rcons in L |- *. exact L. }
 unfold ready,active. case E:(is_zero (Store.acc 76041%num (C.current_values (view_state v))));first reflexivity.
 have Contr:=CSRPortUnitRetire.CSRPortUnitRetire.forward v w u Clear Mid Low E.
 by rewrite Live in Contr.
 }
 have [A [B D]]:=No. exact (conj A (conj B (conj D Zero))).
Qed.
Lemma checked start xs final w x z past j rest m:
 previous39 choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs (j::rest) ->
 logged choices start xs final (w::x::z::past) ->
 demanded choices inputs m (w::x::z::past) ->active w 11610%num=true ->core (z::past)=visible (w::x::z::past).
Proof.
 move=> Rows Init Cut Log Needed Live.
 have NE:xs<>[::].
 { move=> E. have Len:=RFJointPC.length _ _ _ _ _ Log. rewrite E in Len. discriminate Len. }
 have [small [ret [Tiny [Legal [Eq First]]]]]:=RFJointTrapCut.prefix _ _ _ _ _ Run Along Cut NE.
 have Base:=proj2 (First start) Init.
 have Project:=RFJointTrapPC.replay _ _ _ _ _ _ _ Tiny Eq Base Log.
 have Split:samples inputs=cat (samples small) (j::rest) by rewrite Eq.
 have Valid:RFJointActive.valid w:=negbTE Live.
 have [st [Root On]]:=current _ _ _ _ _ _ _ Tiny Project Valid.
 exact (proj1 (RFJointStatusObservation.at_row _ _ _ _ _ _ _ false Tiny Base Project Root On)
   (Rows _ _ _ _ Tiny Legal Split First _ _ _ _ Base Project Live Needed)).
Qed.
Theorem from_row:previous39 choices inputs ->previous_bits choices inputs.
Proof.
 move=> Rows start xs final w x z past j rest m Init Cut Log Needed Live.
 exact (f_equal (field m) (checked _ _ _ _ _ _ _ _ _ _ Rows Init Cut Log Needed Live)).
Qed.
Lemma aligned m n:forall start xs final w x z past j rest,
 size past<=n ->ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs (j::rest) ->logged choices start xs final (w::x::z::past) ->
 demanded choices inputs m (w::x::z::past) ->field m (core (z::past))=field m (spec (w::x::z::past)).
Proof.
 induction n using lt_wf_ind.
 move=> start xs final w x z past j rest Bound Init Full Log Needed.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [Z [X [W [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Full Log.
 subst z x w.
 have Mid:samples inputs=cat (rcons p a) (b::c::j::rest) by rewrite Seq cat_rcons.
 have End:samples inputs=cat (rcons (rcons p a) b) (c::j::rest) by rewrite Seq !cat_rcons.
 have [_ Warm]:=sampled uv _ _ Run End Eu.
 rewrite size_rcons in Warm.
 change (field m (core (lane_store v::past))=field m (retire (lane_store uv) (spec (lane_store wv::lane_store v::past)))).
 rewrite /retire Warm.
 case Live:(active (lane_store uv) 11610%num).
 - exact (Status _ _ _ _ _ _ _ _ _ m Init Full Log Needed Live).
 refine (Logic.eq_trans _ (f_equal (field m) (Logic.eq_sym (idle_report _ _ Live)))).
 have [Cold Reset]:=sampled v _ _ Run Seq Ev.
 have [q [previous0 [sample [observed [LogZ [M [Eq View]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have Len:size p=size past.
 { have Len:=RFJointPC.length _ _ _ _ _ Tail. rewrite !size_rcons in Len. exact (shorten _ _ Len). }
 have Time:=f_equal (fun n:nat=>n==0) Len.
 have ColdP:=Logic.eq_trans Cold Time. have ResetP:=Logic.eq_trans Reset Time.
 clear Cold Reset. rename ColdP into Cold. rename ResetP into Reset.
 destruct past as [|h tail].
 - have Empty:p=[::] :=empty_list _ Len. subst p. apply (f_equal (field m)).
   change (Some start=Some prev) in Exec. have Eq0:=Some_inj Exec. subst prev.
   have [Off _]:=startup v wv uv _ Init Ev Ew.
   have [_ Clear]:=sampled wv _ _ Run Mid Ew.
   rewrite size_rcons in Clear.
   change (RFJointStatusCarry.execute (lane_store v) (zeros 64)=retire (lane_store wv) (spec [::lane_store v])).
   rewrite /RFJointStatusCarry.execute /CSRPortWindow.CSRPortWindow.reset Cold /retire Clear.
   refine (Logic.eq_trans _ (Logic.eq_sym (idle_report _ _ Off))).
   change (CSRPortStatusPorts.CSRPortStatusPorts.status_reset=retire (lane_store v) (zeros 64)). by rewrite /retire Reset.
 have Clear:active (lane_store v) 76042%num=false:=Cold.
 have Silent:=quiet_edge _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu Clear Live.
 refine (Logic.eq_trans (f_equal (field m) (idle_core _ _ _ _ _ _ _ Init LogZ Clear Silent)) _).
 have Less:Nat.lt (size tail) n:=elimT ltP Bound.
 exact (H _ Less _ _ _ _ _ _ _ _ _ (leqnn _) Init End Tail (idle_gap _ _ _ _ _ Live Needed)).
Qed.
Theorem restored:RFJointGuardMode.returns choices inputs.
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Strict Clear Live Normal Issued.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have [_ Left]:=actual _ _ _ _ _ _ _ Init A.
 have [[_ [_ Right]] _]:=actual _ _ _ _ _ _ _ Init D.
 have [Cold _]:=sampled v _ _ Run Cut EX.
 rewrite Clear (RFJointPC.length _ _ _ _ _ Old) in Cold.
 destruct past as [|z tail0];first discriminate Cold.
 have Split:samples inputs=cat (rcons (rcons xs i) j) (k::tail) by rewrite Cut !cat_rcons.
 apply projected. move=> Return.
 have Full:samples inputs=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Cut !cat_rcons.
 have Needed:=use_return _ _ _ _ _ _ _ _ _ _ Init Full Strict D Clear Live Normal Return.
 have Eq:=aligned (machine (lane_store u)) _ _ _ _ _ _ _ _ _ _ (leqnn (size tail0)) Init Split B Needed.
 unfold read in Left. rewrite Right.
 exact (Logic.eq_trans (Logic.eq_sym (field_norm _ _))
    (Logic.eq_trans (f_equal (field _) Left) Eq)).
Qed.
End Derive.
Section Family.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (events choices).
Lemma privilege:RFJointGuardEarlier.previous choices inputs ->previous_bits choices inputs ->
 RFJointGuardEarlier.modes choices inputs.
Proof.
 move=> G S. exact (RFJointGuardMode.mode choices inputs result Run Along G Events
   (restored choices inputs result Run Along Events S)).
Qed.
Theorem joint:
 (previous_bits choices inputs /\ RFJointGuardEarlier.previous choices inputs /\ RFJointGuardTraps.checks choices inputs /\
  lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result))
 <-> (previous_bits choices inputs /\ RFJointGuardEarlier.previous choices inputs /\ RFJointGuardTraps.checks choices inputs /\
      RFJointGuardMaskLast.scope false choices inputs result /\
      RFJointGuardMaskLast.scope true choices inputs result).
Proof.
 split.
 - move=> [S Rows]. split;first exact S.
   exact (proj1 (RFJointEarlierWithUses.joint choices inputs result Run Along Events
     (privilege (proj1 Rows) S)) Rows).
 move=> [S Scope]. split;first exact S.
 exact (proj2 (RFJointEarlierWithUses.joint choices inputs result Run Along Events
   (privilege (proj1 Scope) S)) Scope).
Qed.
End Family.
End RFJointModeStatus.
Definition guard_mode_audit:=
 (@RFJointEventUses.actual,@RFJointDelegated.row30,@RFJointGuardWithUses.joint,@RFJointEarlierWithUses.joint,
  @RFJointGuardMode.update,@RFJointGuardMode.bounded,@RFJointGuardMode.mode,
  @RFJointModeStatus.live,@RFJointModeStatus.current,@RFJointModeStatus.quiet_edge,
  @RFJointModeStatus.projected,@RFJointModeStatus.from_row,@RFJointModeStatus.checked,@RFJointModeStatus.aligned,@RFJointModeStatus.restored,
  @RFJointModeStatus.privilege,@RFJointModeStatus.joint).
Print Assumptions guard_mode_audit.
