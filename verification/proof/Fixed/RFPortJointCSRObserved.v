From NutFixed Require Import RFPortJointBatch RFPortJointMemoryConsumers RFPortJointCounterReference RFPortJointCounterDUT RFPortJointCounterArithmetic RFPortJointCounterEdges RFPortJointIRQStrict ForwardNodes CSRPortResetType CSRPortPCSourceEndpoint CSRPortPCClock.
From firrtl Require Import LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoExpressionFacts LoEvalInputs.
(* Source section Synchronized. *)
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
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointWindow RFPortJointPipeCone RFPortJointPipeHistory RFPortJointReady RFPortLoadHistoryFire MemoryQueueOccupancyStep.
From NutFixed Require Import RFPortJointQueueReset RFPortJointLoadPulse MemoryQueueRunHistory.
From NutFixed Require Import RFPortJointLoadLedger RFPortJointReadValid RFPortLoadHistoryBuffered RFPortLoadReference.
From NutFixed Require Import RFPortJointLoadWindow RFPortLoadHistoryRAM RFPortLoadHistoryReport MemoryDataQueueDequeue RFPortJointLoadCredit RFPortJointBalancedLoad RFPortLoadHistoryControl.
From NutFixed Require Import QueueReceiptCore.
From NutFixed Require QueueReceiptReplay.
From NutFixed Require Import ActualEdgeSnapshot CSRPortBranchHistory CSRPortCommitReady CSRPortCursorBase CSRPortData CSRPortEventClear CSRPortEventPacked CSRPortEventPacket CSRPortEventQueueRead CSRPortEventRequests CSRPortEventTrace CSRPortFetchPage CSRPortHistoryExtras CSRPortIFUFuture CSRPortLog CSRPortModeTime CSRPortPCPulse CSRPortPCSourcePrefix CSRPortPlainWalk CSRPortReturnActive CSRPortThreeView EventPortCommit EventPortSignals FixedCSRAllowed LSUIdleHistory MemoryLaneDecode MemoryLaneReports RFPortJointAlternate RFPortJointCSRForm RFPortJointDestination RFPortJointDestinationISA RFPortJointFrontActual RFPortJointFrontExpanded RFPortJointIRQExactRead RFPortJointISACatalog RFPortJointJumpBase RFPortJointNoATrace RFPortJointPC RFPortJointRecognized RFPortJointReportRows RFPortJointSelectedAddress RFPortJointSharedOwner RFPortJointSignatureOne RFPortJointSignaturePort RFPortJointSignatureWinner RFPortJointTicket RFPortJointWBResolution RFPortJointWriteAtEX RFPortLoadHistoryIssue.
From NutFixed Require Import RFPortJointCounterWinners RFPortJointCounterBalance RFPortJointGuardOperand RFPortJointGuardOrigin
 RFPortJointMode CSRPortCompressedRead CSRPortMisaHistory CSRPortMisaStep CSRPortIRQPorts CSRPortTrapLogic CSRPortGuardPolicy CSRPortGuardIntent RFPortJointGuardVisible CSRPortReducedTrace CSRPortModeTime CSRPortGuardMasks CSRPortPlainAccess CSRPortOpcode
 CSRPortALU CSRPortWritePolicy CSRPortDecodedSync CSRPortSyncCells FixedCSRGuards RFPortJointIRQLatest RFPortJointIRQReadback RFPortJointIRQExactRead
 RFPortJointIRQSpecialRead RFPortJointIRQVisible RFPortJointIRQStep RFPortJointIRQInduction
 RFPortJointSatpVisible RFPortJointMisaVisible CSRPortPlainRead RFPortCSRBinding CSRPortUniform CSRPortIRQExposure
 CSRPortIRQFields CSRPortPhysical FixedCSRReadResult CSRPortOldBank FixedCSRPresence FixedCSRPrefixWires
 RFPortJointCSRFrame CSRPortOwnedOperation RFPortJointIRQRules RFPortJointIRQInduction RFPortJointIRQOrigin
 FixedCSRReadPorts LatestBoolSources RFPortJointThree CSRPortTransaction CSRPortOpcode CSRPortEventClear.
From NutFixed Require LatestVisibleWrite.

Module RFJointCSRObserved.
Import RFJointCounterWindow RFLocalStep RFObservation ReferenceLayout CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Theorem at_row choices inputs result start u w x past e k state :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 logged choices start (samples inputs) (C.final_state result) (u::w::x::past) ->
 C.state_at [::] (C.final_state result)=Some state ->
 List.In e lanes ->
 enabled (target (path e)) choices (R.observation_phase inputs) state ->
 selected e u=Some (RFJointCSRForm.output k) ->
 wrote (index e) w=true -> RFCommit.owner (x::past)=Some x ->
 Store.acc 8279%num w=from_nat 3 3 ->
 (property (target (path e)) choices (R.observation_phase inputs) (C.final_state result)
  <-> nbits.NBitsDef.low 64 (Store.acc 8857%num x)=nbits.NBitsDef.low 64 (Store.acc (RFJointCSRForm.output k) u)).
Proof.
 move=> Run Init Log Root Member On Sel Hit Own Unit.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 have [observed [entries [Recorded [[base [Old D]] Values]]]]:=generated_observation _ _ _ Run.
 rewrite (S.root Snap) in Recorded. have SameSt:=Some_inj Recorded. subst observed.
 unfold ProtocolRun.initial_run in Init,Old.
 have SameStart:=Some_inj (Logic.eq_trans (Logic.eq_sym Init) Old). subst base.
 have SameLog:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log D. subst entries.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Last:=view_root uv. rewrite (S.root Snap) in Last.
 have Ended:u=C.current_values st by rewrite U /lane_store (Some_inj Last).
 clear U. subst u.
 have [q [before [j [final [v [Eq Wire]]]]]]:=RFPortJointCSR.RFJointCSR.from_csr _ _ _ _ _ _ _ Tail Own Unit.
 subst x.
 have [_ [_ [Port Size]]]:=RFEffect.facts e Member.
 have Route:=RFAssertions.routed e Member.
 have Checked:=N.all_list_member _ _ _ _ all_routes_checked Route.
 have [Left Right]:=routed_operands Snap (path e) Checked.
 have Row:List.In (target (path e)) rows.
 { rewrite -all_targets. apply List.in_map. exact Route. }
 have LW:size (Store.acc (lhs (target (path e))) (C.current_values st))=width (target (path e)).
 { by rewrite Left fit_uint_low size_low. }
 have RW:size (Store.acc (rhs (target (path e))) (C.current_values st))=width (target (path e)).
 { by rewrite Right fit_uint_low size_low. }
 have Idx:List.In (index e) (iota 1 31).
 { rewrite -ReferenceLayout.indices. exact (List.in_map index lanes e Member). }
 refine (iff_trans (CheckerRowsExact.CheckerRowsExact.property_iff Snap _ Row LW RW) _).
 rewrite Left Right Port Size (Values _ Idx) (fit_at_width _ _ (source_width _)) (RFEffect.effect Snap e Member).
 cbn [behead]. rewrite local_write Hit Wire ref_select Sel.
 split;[move=> H; exact (H On)|move=> H _;exact H].
Qed.
End RFJointCSRObserved.


Module RFJointCSRObservedPorts.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation satp:=CSRPortUniform.CSRPortUniform.USatp.
Local Notation sid:=CSRPortUniform.CSRPortUniform.addr.
Local Notation misa:=CSRPortIRQFields.CSRPortIRQFields.ISA.
Local Notation mid:=CSRPortIRQFields.CSRPortIRQFields.addr.
Local Notation initial:=CSRPortIRQPorts.CSRPortIRQPorts.misa_reset.
Theorem ports choices inputs result start xs final y w x past rest k:
 generated_lo_run choices inputs=Some result ->
 initial_run choices inputs start ->samples inputs=xs++rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 nbits.NBitsDef.low 64 (Store.acc 8857%num x)=nbits.NBitsDef.low 64 (Store.acc (RFJointCSRForm.output k) y) ->
 RFJointIRQExactRead.ports k y x.
Proof.
 move=> Run Init At Log Same Mode Eq.
 have Ret:=RFPortJointMisa.RFJointMisa.retained _ _ _ _ _ _ _ _ _ _ Run Init At Log.
 have [p [s0 [i [u [Earlier [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s1 [j [m [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 have [r [s2 [a [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 subst x y.
 have SU:=RFStorage.snapshot u. have SV:=RFStorage.snapshot v.
 unfold lane_store in Eq,Same,Ret,Mode |- *.
 rewrite (RFPortCSRBinding.CSRBinding.actual SV) in Eq.
 have Key:forall a,Store.acc 19671%num (C.current_values (view_state u))=a ->
    a \in FixedCSRPresence.FixedCSRPresence.keys ->
    (FixedCSRPrefixWires.FixedCSRPrefixWires.code == a)=false ->
    Store.acc 76944%num (C.current_values (view_state v))=Store.acc (RFPortJointCSR.RFJointCSR.output k) (C.current_values (view_state u)) /\
    RFPortCSRBinding.CSRBinding.D.pick (C.current_values (view_state v))
      (RFPortCSRBinding.CSRBinding.D.lookup a RFPortCSRBinding.CSRBinding.entries)=
      FixedCSRReadResult.FixedCSRReadResult.visible (C.current_values (view_state u)) a.
 { move=> aa Adr Listed Other. rewrite -Adr in Listed Other.
   have Inc:=CSRPortOldBank.CSRPortOldBank.member _ _ Listed.
   have Read:=FixedCSRReadResult.FixedCSRReadResult.readback SU k Mode Inc Other.
   unfold RFJointCSRForm.output in Eq. rewrite Read in Eq.
   unfold FixedCSRReadResult.FixedCSRReadResult.visible in Eq.
   rewrite (low_low _ (leqnn 64)) in Eq.
   split.
   - unfold RFPortJointCSR.RFJointCSR.output. rewrite (CSRPortPlainRead.CSRPortPlainRead.actual SV) Read. exact Eq.
   - unfold RFPortCSRBinding.CSRBinding.choice in Eq. rewrite Same Adr in Eq. exact Eq. }
 split.
 - move=> Adr. have [_ A]:=Key (sid satp) Adr ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity).
   exact (Logic.eq_trans (Logic.eq_sym (CSRPortUniform.CSRPortUniform.reference SU satp))
     (Logic.eq_trans (Logic.eq_sym A) (CSRPortUniform.CSRPortUniform.dut SV satp))).
 split.
 - move=> Adr. have [_ A]:=Key (mid misa) Adr ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity).
   have H:=CSRPortPhysical.CSRPortPhysical.current SU CSRPortPhysical.CSRPortPhysical.RMisa.
   have E:CSRPortData.CSRPortData.read (C.current_values (view_state u)) 11521%num=initial:=
     Logic.eq_trans (Logic.eq_sym H) Ret.
   have SameM:=Logic.eq_trans (Logic.eq_sym (CSRPortIRQExposure.CSRPortIRQExposure.dut SV misa))
      (Logic.eq_trans A (CSRPortIRQFields.CSRPortIRQFields.reference SU misa)).
   change (CSRPortData.CSRPortData.read (C.current_values (view_state v)) 76609%num=
     CSRPortIRQFields.CSRPortIRQFields.project misa
      (CSRPortData.CSRPortData.read (C.current_values (view_state u)) 11521%num)) in SameM.
   rewrite E in SameM. exact (Logic.eq_trans SameM (Logic.eq_sym
      (CSRPortIRQFields.CSRPortIRQFields.agrees misa initial Logic.eq_refl))).
 move=> b Adr. exact (proj1 (Key (RFJointIRQPrior.addr b false) Adr
   ltac:(destruct b;vm_compute;reflexivity) ltac:(destruct b;vm_compute;reflexivity))).
Qed.
Import RFJointIRQLedger RFJointIRQRules RFJointIRQOperands RFJointIRQPrior RFJointIRQReadback.
(* Equality of a real observed read implies every non-common bit agrees.
   This direction never appeals to the common-bit induction premise. *)
Lemma machine_only b xs ys:
 exposed b false (core b xs)=projected b false (spec b ys) ->
 RFJointIRQReadback.residual b false xs ys.
Proof.
 move=> Eq i N Out.
 have [D R0]:=machine_view b i xs ys N.
 have B:first (dport b i) xs=first (rport b i) (tagged ys) by rewrite -D -R0 Eq.
 exact (proj1 (RFJointIRQRules.simplify _ _ _ _ N)
    (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _) B)).
Qed.
Lemma necessary_irq choices inputs start xs final y w x past b k:
 initial_run choices inputs start ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 Store.acc 78898%num x=addr b false -> Store.acc 19671%num y=addr b false ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 Store.acc 76944%num x=Store.acc (RFPortJointCSR.RFJointCSR.output k) y ->
 RFJointIRQReadback.residual b false past (w::x::past).
Proof.
 move=> Init Log Dut Ref Mode Eq.
 have [p [pr [a [v [Older [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [mid [j [m [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Older.
 have L:=issued_old Init Before b false Dut.
 have R0:=reported_old Init Log b false (FixedCSRReadPorts.FixedCSRReadPorts.read k) Ref Mode.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Key:addr b false \in FixedCSRPresence.FixedCSRPresence.keys by destruct b;vm_compute;reflexivity.
 have Other:(FixedCSRPrefixWires.FixedCSRPrefixWires.code == addr b false)=false by destruct b;vm_compute;reflexivity.
 rewrite -Ref in Key Other. rewrite Y in Mode Key Other R0 Eq.
 unfold lane_store in Mode,Key,Other,R0,Eq.
 have Inc:=CSRPortOldBank.CSRPortOldBank.member _ _ Key.
 rewrite (FixedCSRReadResult.FixedCSRReadResult.actual Snap _ Mode Inc Other) in R0.
 unfold RFPortJointCSR.RFJointCSR.output in Eq. rewrite (FixedCSRReadResult.FixedCSRReadResult.readback Snap k Mode Inc Other) in Eq.
 exact (machine_only b _ _ (Logic.eq_trans (Logic.eq_sym L) (Logic.eq_trans Eq R0))).
Qed.
Theorem required choices inputs result start xs final y w x past rest k:
 generated_lo_run choices inputs=Some result ->
 initial_run choices inputs start ->samples inputs=xs++rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 nbits.NBitsDef.low 64 (Store.acc 8857%num x)=nbits.NBitsDef.low 64 (Store.acc (RFJointCSRForm.output k) y) ->
 RFJointSelectedSources.prior y w x past.
Proof.
 move=> Run Init At Log Same Mode Warm Data.
 have [T [M Bits]]:=RFJointCSRObservedPorts.ports _ _ _ _ _ _ _ _ _ _ _ k Run Init At Log Same Mode Data.
 split;first exact (fun A=>proj1 (RFJointIRQSpecialRead.satp_link Init Log) (T A)).
 split;first exact (fun A=>proj1 (RFJointIRQSpecialRead.misa_link Run Init At Log Warm) (M A)).
 move=> b Adr.
 exact (proj1 (RFJointIRQLatest.readback b false _ _)
    (necessary_irq _ _ _ _ _ _ _ _ _ b k Init Log (Logic.eq_trans Same Adr) Adr Mode (Bits b Adr))).
Qed.
End RFJointCSRObservedPorts.



Module RFJointGuardOnly.
Import LoRunPrefixSamples.LoRunPrefixSamples ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows RFObservation CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation epc:=CSRPortGuardMasks.CSRPortGuardMasks.EPC.
Local Notation vec:=CSRPortGuardMasks.CSRPortGuardMasks.VEC.
Local Notation addr:=CSRPortGuardMasks.CSRPortGuardMasks.addr.
Local Notation idx:=CSRPortGuardMasks.CSRPortGuardMasks.bit.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation limits:=CSRPortDecodedSync.CSRPortDecodedSync.limits_only.
Local Notation chosen:=CSRPortSyncCells.CSRPortSyncCells.selected.
Local Notation drive:=CSRPortOpcode.CSRPortOpcode.drive.
Local Notation data:=CSRPortALU.CSRPortALU.data.
Local Notation operand:=RFJointGuardOperand.operand.
Local Notation masked:=RFJointGuardOrigin.old.
Definition source y past :=
 forall f,fetched f y -> denied y=false ->requests_write f y=true ->
 (Store.acc 19671%num y=from_nat 12 833 -> operand f y 0=masked false past) /\
 (Store.acc 19671%num y=from_nat 12 773 -> operand f y 1=false).
Definition previous x y:=
 forall f,fetched f y -> chosen y -> denied y=false ->limits x y f.
Definition packet choices start path (_ _:C.circuit_state) final x y:=
 forall w past,logged choices start path final (y::w::x::past) ->source y (w::x::past).
Definition scope choices inputs:=CSRPortModeTime.CSRPortModeTime.windows choices inputs (packet choices).
Lemma listed y n: (n=833 \/ n=773) -> Store.acc 19671%num y=from_nat 12 n ->
 chosen y /\ hit y n=true.
Proof.
 move=> Either Adr.
 have Good:hit y n=true by rewrite /CSRPortWritePolicy.CSRPortWritePolicy.hit Adr;case:Either=> ->;vm_compute;reflexivity.
 split;last exact Good. exists n. split;last exact Good.
 case:Either=> ->;cbn [CSRPortSyncCells.CSRPortSyncCells.addresses List.In];tauto.
Qed.
Section Local.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Lemma at_row start xs final rest y w x past:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs final (y::w::x::past) ->
 (previous x y <->source y (w::x::past)).
Proof.
 move=> Init Cut Log.
 have High:=RFJointMode.startup _ _ _ Run. rewrite Cut in High.
 have H:RFJointMode.high xs by destruct xs;[exact Logic.I|exact High].
 have [P _]:=RFJointMode.history _ _ _ _ _ _ Init Log H.
 have Mode:=proj2 P ltac:(discriminate).
 have A0:=RFJointGuardOrigin.physical_bit _ _ _ _ _ _ _ false Init Log.
 have A1:=RFJointGuardOrigin.physical_bit _ _ _ _ _ _ _ true Init Log.
 change (nth false (Store.acc 20529%num y) 0=masked false (w::x::past)) in A0.
 change (nth false (Store.acc 19340%num y) 1=false) in A1.
 have [p [prev [i [u [Tail [Y [Span Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Saved:CSRPortMisaStep.CSRPortMisaStep.saved CSRPortIRQPorts.CSRPortIRQPorts.misa_reset prev.
 { have T:=fun H0=>proj2 (RFJointMode.history _ _ _ _ _ _ Init Tail H0).
   rewrite Span in H. destruct p as [|hd tl].
   - have Bad:=proj2 (T Logic.I). discriminate Bad.
   exact (T H). }
 have Cbit:NBitsDef.extract 2 2 (Store.acc 20533%num (lane_store u))=[::true].
 { have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Saved Eval) _ (view_root u).
   by rewrite /lane_store Hist. }
 subst y. have Snap:=RFStorage.snapshot u.
 have Width:=proj2 (FixedCSRGuards.FixedCSRGuards.address Snap).
 have Lens:size (Store.acc 19671%num (lane_store u))= 12:=Width.
 have Bit:forall p f,Store.acc 19671%num (lane_store u)=addr p ->
   nth false (data (drive f (lane_store u))) (idx p)=operand f (lane_store u) (idx p).
 { move=> field f Eq. apply (RFJointGuardOperand.projected Snap field Eq Mode).
   move=> k Ep. have Key:addr field \in FixedCSRPresence.FixedCSRPresence.keys by destruct field;vm_compute;reflexivity.
   rewrite -Eq in Key.
   have Inc:=CSRPortOldBank.CSRPortOldBank.member _ _ Key.
   by rewrite (CSRPortCompressedRead.CSRPortCompressedRead.actual Snap k Mode Inc Cbit) Eq. }
 split.
 - move=> Old f Fetch Allowed Write. split.
   + move=> Adr.
     have [Sel Hit]:=listed _ 833 (or_introl Logic.eq_refl) Adr.
     have Check:=proj1 (Old f Fetch Sel Allowed) Hit.
     rewrite Write in Check.
     exact (Logic.eq_trans (Logic.eq_sym (Bit epc f Adr)) (Logic.eq_trans (Logic.eq_sym Check) A0)).
   move=> Adr.
   have [Sel Hit]:=listed _ 773 (or_intror Logic.eq_refl) Adr.
   have Check:=proj2 (Old f Fetch Sel Allowed) Hit.
   rewrite Write in Check.
   exact (Logic.eq_trans (Logic.eq_sym (Bit vec f Adr)) (Logic.eq_trans (Logic.eq_sym Check) A1)).
 move=> New f Fetch Sel Allowed. split;move=> Hit;case W:(requests_write f (lane_store u));try exact Logic.I.
 - have Adr:=selected_address _ _ Lens Hit.
   exact (Logic.eq_trans A0 (Logic.eq_trans (Logic.eq_sym (proj1 (New f Fetch Allowed W) Adr))
      (Logic.eq_sym (Bit epc f Adr)))).
 have Adr:=selected_address _ _ Lens Hit.
 exact (Logic.eq_trans A1 (Logic.eq_trans (Logic.eq_sym (proj2 (New f Fetch Allowed W) Adr))
    (Logic.eq_sym (Bit vec f Adr)))).
Qed.
Theorem equivalent:
 CSRPortReducedTrace.CSRPortReducedTrace.sync_writes choices inputs <->scope choices inputs.
Proof.
 split.
 - move=> Old start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB y past Log.
   have Seq:samples inputs=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Cut !cat_rcons.
   exact (proj1 (at_row _ _ _ _ _ _ _ _ Init Seq Log)
     (Old _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB)).
 move=> New start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Seq:samples inputs=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Cut !cat_rcons.
 exact (proj2 (at_row _ _ _ _ _ _ _ _ Init Seq D)
    (New _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB _ _ D)).
Qed.
End Local.
End RFJointGuardOnly.



Module RFJointGuardLast.
Import CheckerRows.CheckerRows RFJointGuardLedger RFJointGuardOrigin
 CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortData.CSRPortData
 LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
(* These tests are about the latest effective update of each bit.
   A masked reference software write never replaces the retained bit.
   In contrast to the induction premise, a later write can hide an
   earlier discrepancy here. *)
Definition issued_bit b i s:=
 if CSRPortTrapLogic.CSRPortTrapLogic.reset s then Some false else
 match RFJointGuardLedger.issued b s with
 | Some (Software req)=>Some (RFJointIRQOperands.requested i req)
 | Some (Trap pc)=>Some (nth false pc i)
 | None=>None end.
Definition retained (b:bool) stores :=
 if b then false else
 match stores with
 | [::]=>false
 | y::past=>if machine y then nth false (Store.acc 19147%num y) 0 else recent past
 end.
Definition last b i stores :=
 LatestVisibleWrite.latest (issued_bit b i) (fun a=>a) false (behead (behead stores)).
Lemma driven b i s:i<64 -> dport b i s=issued_bit b i s.
Proof.
 move=> N. rewrite /issued_bit /dport. case:(CSRPortTrapLogic.CSRPortTrapLogic.reset s);first reflexivity.
 case:(RFJointGuardLedger.issued b s)=>[[req|pc]|];try reflexivity.
 exact (f_equal (@Some bool) (RFJointIRQOperands.request_bit i req N)).
Qed.
Lemma driven_history b i stores:i<64 ->nth false (core b (behead (behead stores))) i=last b i stores.
Proof.
 move=> N. rewrite (dut_bit _ _ _ N) /last.
 elim:(behead (behead stores))=>[|x older IH];first reflexivity.
 cbn [LatestVisibleWrite.latest]. by rewrite (driven _ _ _ N) IH.
Qed.
Lemma no_pc q:RFJointGuardOrigin.trap q=None ->
 (match q with Some (Trap pc)=>Some (nth false pc 1)|_=>None end)=None.
Proof. by case:q=>[[op|pc]|]. Qed.
Lemma current b stores:nth false (visible b stores) (offset b)=retained b stores.
Proof.
 have N:offset b<64 by destruct b;reflexivity.
 case:stores=>[|x older];first by destruct b;apply reset_zero.
 rewrite /visible /report (from_spec b _ _ _ N) (prior_bit b older).
 have E:=raw_reference b (false,x).
 change (pulse (checked_bit b (offset b)) (reported b x)=exception_source b (false,x)) in E.
 destruct b.
 - change (pulse (checked_bit true (offset true)) (reported true x)=
      match CSRPortGuardIntent.Instructions.mtvec_reference x with Some (Trap pc)=>Some (nth false pc 1)|_=>None end) in E.
   rewrite E (no_pc _ (RFJointGuardOrigin.mtvec x)). reflexivity.
 change (pulse (checked_bit false (offset false)) (reported false x)=
      trap (CSRPortGuardIntent.Instructions.mepc_reference x)) in E.
 rewrite E RFJointGuardOrigin.mepc /retained. case:(machine x);reflexivity.
Qed.
Definition payload b stores:=
 last b (offset b) stores=retained b stores /\
 forall i,i<64 ->i<>offset b ->
   last b i stores=LatestVisibleWrite.latest (rport b i) (fun a=>a) false (samples_at_output stores).
Lemma history_iff b stores:preserved b stores <->payload b stores.
Proof.
 refine (iff_trans (whole b stores) _).
 have N:offset b<64 by destruct b;reflexivity.
 split.
 - move=> Eq. split.
   + by rewrite -(driven_history _ _ _ N) -(current b stores) Eq.
   move=> i Bound _. by rewrite -(driven_history _ _ _ Bound) -(ref_output _ _ _ Bound) Eq.
 move=> [Bit Rest]. apply (@eq_from_nth _ false);first by rewrite core_size visible_size.
 move=> i. rewrite core_size. move=> Bound. rewrite (driven_history b i stores Bound).
 case:(boolP (i==offset b))=>[/eqP ->|Other];first by rewrite current.
 rewrite (ref_output _ _ _ Bound). exact (Rest _ Bound (fun E=>negP Other (introT eqP E))).
Qed.
Definition scope b choices inputs result:=
 forall initial stores state,ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b) choices (R.observation_phase inputs) state ->
 payload b stores.
Theorem line_iff b choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (CheckerRows.CheckerRows.property (line b) choices (R.observation_phase inputs) (C.final_state result) <->
  scope b choices inputs result).
Proof.
 move=> Run. refine (iff_trans (run_iff b _ _ _ Run) _).
 split;move=> Rows initial stores state Init Log Top On.
 - exact (proj1 (history_iff _ _) (Rows initial stores state Init Log Top On)).
 exact (proj2 (history_iff _ _) (Rows initial stores state Init Log Top On)).
Qed.
Theorem mepc_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_54_33 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope false choices inputs result).
Proof. exact (line_iff false choices inputs result). Qed.
Theorem mtvec_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_50_37 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope true choices inputs result).
Proof. exact (line_iff true choices inputs result). Qed.
End RFJointGuardLast.



Module RFJointObservedPrefix.
Import LoRunPrefixSamples.LoRunPrefixSamples CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 RFJointTicket RFJointDestination RFJointSignatureOne RFJointCounterWinners
 RFJointIRQStrictTickets.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module lanes writes.
Definition numerical c w x older :=RFJointCounterBalance.balance
 (match c with RFJointCounterWindow.Cycle=>true|RFJointCounterWindow.Instret=>false end)
 older (w::x::older).
Lemma numerical_iff c w x older:
 RFJointCounterReplay.aligned c w x older <-> numerical c w x older.
Proof.
 destruct c;[exact (RFJointCounterBalance.exact_balance true older (w::x::older))|
 exact (RFJointCounterBalance.exact_balance false older (w::x::older))].
Qed.
Definition readings u w x older:=
 RFJointSelectedSources.prior u w x older /\
 forall c, Store.acc 19671%num u=RFJointCounterWindow.addr c -> numerical c w x older.
(* The only data operation guard is a nonzero CSR command at EX.
   No equality of addresses, banks or payloads is part of the guard. *)
Definition qualified choices inputs :=
 forall start xs states u w x older rest e k,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u ->RFJointActive.fired x -> RFCommit.owner (x::older)=Some x ->
 List.In e lanes -> selected e u=Some (RFPortJointCSR.RFJointCSR.output k) ->
 wrote (index e) w=true ->Store.acc 8366%num x<>zeros 7 ->
 readings u w x older.
Definition selected_reads choices inputs :=
 forall start xs states u w x older rest e k,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u ->RFJointActive.fired x -> RFCommit.owner (x::older)=Some x ->
 List.In e lanes -> selected e u=Some (RFPortJointCSR.RFJointCSR.output k) ->
 wrote (index e) w=true ->
 readings u w x older.
Lemma forget_command choices inputs:
 selected_reads choices inputs -> qualified choices inputs.
Proof.
 move=> Rows start xs states u w x older rest e k Init Cut Log Live Fire Own Member Sel Hit _.
 exact (Rows start xs states u w x older rest e k Init Cut Log Live Fire Own Member Sel Hit).
Qed.
Theorem necessary choices inputs result:
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 RFJointCounterPrefix.observed choices inputs -> winning choices inputs /\ qualified choices inputs.
Proof.
 move=> Run Along All. split;first exact (RFJointCounterPrefix.necessary _ _ _ Run Along All).
 move=> start xs states u w x older rest e k Init Cut Log Live Fire Own Member Sel Hit Op.
 have [p [s [i [uv [_ [U [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Nonempty:xs<>[::].
 { move=> Empty. have E:=f_equal (@size C.sample) Shape. rewrite Empty size_rcons in E. discriminate E. }
 have [small [ret [SmallRun [SmallAlong [Eq First]]]]]:=
    PCStrictCut.prefix choices inputs result xs rest Run Along Cut Nonempty.
 have Split:samples inputs=cat (samples small) rest by rewrite Eq.
 have Compare:=RFJointCounterEnable.lane choices small ret e (All _ _ _ SmallRun SmallAlong Split First) Member.
 have Source:=CSRPortOwnedOperation.CSRPortOwnedOperation.operands uv Eval.
 rewrite -U in Source.
 have Fetch:=RFJointCSRForm.fetched k e u Source Sel.
 have [Warm Unit]:=RFJointCSRFrame.recovered _ _ _ _ _ _ _ _ _ _ _ _ Run Init Cut Log Fetch Fire.
 have Same:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ e k Run Init Cut Log Sel Op.
 have Base:=proj2 (First start) Init.
 have [actual [stores [Root [[initial [Started Recorded]] _]]]]:=RFObservation.generated_observation _ _ _ SmallRun.
 have Base0:=Base. unfold ProtocolRun.initial_run in Base0,Started.
 have Same0:=Some_inj (Logic.eq_trans (Logic.eq_sym Base0) Started). subst initial.
 have History:logged choices start (samples small) states (u::w::x::older) by rewrite Eq.
 have SameLog:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ History Recorded. subst stores.
 have [st [Here On]]:=RFJointCounterEnable.current choices small ret start u w _ e SmallRun Recorded Member Live.
 have Data:=proj1 (RFJointCSRObserved.at_row choices small ret start u w x older e k st
    SmallRun Base Recorded Here Member On Sel Hit Own Unit) Compare.
 have [P _]:=RFJointMode.history _ _ _ _ _ _ Base Recorded (RFJointMode.startup _ _ _ SmallRun).
 have Mode:=proj2 P ltac:(discriminate).
 split;first exact (RFJointCSRObservedPorts.required _ _ _ _ _ _ _ _ _ _ _ k Run Init Cut Log Same Mode Warm Data).
 move=> c Adr. apply (proj1 (numerical_iff c w x older)). exact (proj1 (RFJointCounterReplay.observed choices small ret start u w x older e k c st
   SmallRun Base Recorded Here Member On Sel Hit Own Unit Same Adr) Compare).
Qed.
Import CSRPortData.CSRPortData CSRPortEventTrace.CSRPortEventTrace
 CSRPortEventPacked.CSRPortEventPacked CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventPacket.CSRPortEventPacket.
(* Only the reserved-packet part of the preceding memory/event window is
   needed to rule out an override. Flag15 follows from the generated wires. *)
Theorem issued choices inputs result start xs states u w x older rest e k:
 generated_lo_run choices inputs=Some result ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (RFJointPageRetire.request choices) ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 RFObservation.logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> selected e u=Some (RFPortJointCSR.RFJointCSR.output k) ->
 Store.acc 8366%num x<>zeros 7.
Proof.
 move=> Run Prior Init Cut Log Live Sel.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
    RFJointThree.window _ _ _ _ _ _ _ _ _ _ Cut Log.
 subst x w u.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
 have [past [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old Ev (view_root v).
 have B:=RFObservation.append _ _ _ _ _ b s1 _ A ltac:(by rewrite size_rcons) (view_root wv).
 have D:=RFObservation.append _ _ _ _ _ c states _ B ltac:(by rewrite !size_rcons) (view_root uv).
 have Valid:active (lane_store uv) 11610%num=true:=negbT Live.
 have [Blocked _]:=Prior _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu _ past D Valid.
 have Fetch:=RFJointCSRForm.fetched k e (lane_store uv)
    (CSRPortOwnedOperation.CSRPortOwnedOperation.operands uv Eu) Sel.
 have [Word _]:=CSRPortTransaction.CSRPortTransaction.align v wv uv _ (CSRPortOwnedOperation.CSRPortOwnedOperation.operands uv Eu) Fetch.
 change (Store.acc 19145%num (lane_store uv)=CSRPortOpcode.CSRPortOpcode.instruction (Store.acc 76035%num (lane_store v))) in Word.
 have Code:=proj2 Fetch. rewrite Word in Code.
 have Clear:CSRPortEventClear.CSRPortEventClear.pass (origin past).
 { have Packet:silent (origin past) /\ value Flag26 (origin past)=false /\ value Flag15 (origin past)=false.
   { case:(RFJointEventOverride.classify _ _ _ _ _ _ Init Old _ _ _ v)=>[Override|Done];last exact Done.
     have [Mask PC]:=Blocked Override.
     have Quiet:=proj2 (RFJointIRQSource.packet _ _ _ _ _ Old) Mask.
     have NoPage:=RFJointIPFWires.visible choices inputs result Run start p a b c rest prev s0 s1 states past
       v wv uv Init Seq Old Ev Valid.
     exact (conj Quiet (conj (proj1 (RFJointAccessPC.boundary _ _ _ _ _ Old) PC) NoPage)). }
   move:Packet. case:(origin past)=>[[pkt side]|];last exact (fun _=>Logic.I).
   move=> [Quiet Rest]. split;first by rewrite Quiet.
   exact Rest. }
 have [_ [_ Func]]:=RFJointCSRPacket.decoded_packet _ _ _ _ _ _ _ _ Init A Code Clear.
 rewrite Func. destruct k;discriminate.
Qed.
(* A necessary boundary on just the last observation. No earlier GPR
   comparison or earlier selected-read premise is used in this direction. *)
Definition final_rows choices inputs result :=
 forall start u w x older e k,
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) (u::w::x::older) ->
 RFJointActive.valid u ->RFJointActive.fired x -> RFCommit.owner (x::older)=Some x ->
 List.In e lanes -> selected e u=Some (RFPortJointCSR.RFJointCSR.output k) ->
 wrote (index e) w=true ->readings u w x older.
Definition final_qualified choices inputs result :=
 forall start u w x older e k,
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) (u::w::x::older) ->
 RFJointActive.valid u ->RFJointActive.fired x -> RFCommit.owner (x::older)=Some x ->
 List.In e lanes -> selected e u=Some (RFPortJointCSR.RFJointCSR.output k) ->
 wrote (index e) w=true ->Store.acc 8366%num x<>zeros 7 ->readings u w x older.
Definition earlier_rows choices inputs :=
 forall start xs states u w x older i rest e k,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++i::rest ->
 RFObservation.logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u ->RFJointActive.fired x -> RFCommit.owner (x::older)=Some x ->
 List.In e lanes -> selected e u=Some (RFPortJointCSR.RFJointCSR.output k) ->
 wrote (index e) w=true ->readings u w x older.
Definition event_fields choices inputs :=
 CSRPortModeTime.CSRPortModeTime.windows choices inputs RFJointMemoryCause.required /\
 RFJointGuardOnly.scope choices inputs /\
 CSRPortReducedTrace.CSRPortReducedTrace.state_writes choices inputs.
Theorem fields_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (event_fields choices inputs <->RFJointIRQWindow.fields choices inputs).
Proof.
 move=> Run. have E:=RFJointGuardOnly.equivalent choices inputs result Run.
 split;move=> [Memory [Sync State]].
 - exact (conj Memory (conj (proj2 E Sync) State)).
 exact (conj Memory (conj (proj1 E Sync) State)).
Qed.
Section All.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Fields0:event_fields choices inputs.
Let Fields:=proj1 (fields_iff choices inputs result Run) Fields0.
Hypothesis Prior0:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (RFJointPageRetire.request choices).
Lemma expand_command:qualified choices inputs ->selected_reads choices inputs.
Proof.
 move=> Policy start xs states u w x older rest e k Init Cut Log Live Fire Own Member Sel Hit.
 exact (Policy start xs states u w x older rest e k Init Cut Log Live Fire Own Member Sel Hit
   (issued choices inputs result start xs states u w x older rest e k Run Prior0 Init Cut Log Live Sel)).
Qed.
Lemma counter_rows:selected_reads choices inputs ->winning choices inputs.
Proof.
 move=> Rows start xs states u w x past rest row k c e Init Cut Log Live Fire Own EX Writer NZ K Legal Adr Member Id Sel Hit Unit Aligned.
 exact (proj2 (numerical_iff c w x past) (proj2 (Rows start xs states u w x past rest e k Init Cut Log Live Fire Own Member Sel Hit) c Adr)).
Qed.
Lemma restore:qualified choices inputs ->RFJointSelectedSources.fields choices inputs.
Proof.
 move=> Policy. split;first exact Fields.
 move=> start xs states u w x older rest Init Cut Log Live Fire Own EX f e k Common Index Member Sel Hit Mode Earlier.
 exact (proj1 (expand_command Policy start xs states u w x older rest e k Init Cut Log Live Fire Own Member Sel Hit)).
Qed.
Theorem exact_prefixes :
 RFJointCounterPrefix.observed choices inputs <-> winning choices inputs /\ qualified choices inputs.
Proof.
 split;first exact (necessary _ _ _ Run Along).
 move=> [Win Policy].
 exact (RFJointCounterPrefix.sufficient choices inputs result Run Along Front Routes
   (restore Policy) Prior0 Win).
Qed.
(* The original history predicate follows too, so neither Unit nor Warm
   is exported as a premise at this interface. *)
Theorem selected_prefixes:
 RFJointCounterPrefix.observed choices inputs <->selected_reads choices inputs.
Proof.
 split.
 - move=> Obs. exact (expand_command (proj2 (necessary _ _ _ Run Along Obs))).
 move=> Rows. exact (proj2 exact_prefixes (conj (counter_rows Rows) (forget_command _ _ Rows))).
Qed.
Theorem necessary_last:
 RFIMC.nonzero_gprs choices inputs result -> final_qualified choices inputs result.
Proof.
 move=> Gpr start u w x older e k Init Log Live Fire Own Member Sel Hit Op.
 have Cut:samples inputs=cat (samples inputs) [::]:=Logic.eq_sym (cats0 _).
 have [p [s [i [uv [_ [U [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Compare:=RFJointCounterEnable.lane choices inputs result e Gpr Member.
 have Source:=CSRPortOwnedOperation.CSRPortOwnedOperation.operands uv Eval. rewrite -U in Source.
 have Fetch:=RFJointCSRForm.fetched k e u Source Sel.
 have [Warm Unit]:=RFJointCSRFrame.recovered _ _ _ _ _ _ _ _ _ _ _ _ Run Init Cut Log Fetch Fire.
 have Same:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ e k Run Init Cut Log Sel Op.
 have [st [Here On]]:=RFJointCounterEnable.current choices inputs result start u w _ e Run Log Member Live.
 have Data:=proj1 (RFJointCSRObserved.at_row choices inputs result start u w x older e k st
    Run Init Log Here Member On Sel Hit Own Unit) Compare.
 have [P _]:=RFJointMode.history _ _ _ _ _ _ Init Log (RFJointMode.startup _ _ _ Run).
 have Mode:=proj2 P ltac:(discriminate).
 split;first exact (RFJointCSRObservedPorts.required _ _ _ _ _ _ _ _ _ _ _ k Run Init Cut Log Same Mode Warm Data).
 move=> c Adr. apply (proj1 (numerical_iff c w x older)). exact (proj1 (RFJointCounterReplay.observed choices inputs result start u w x older e k c st
   Run Init Log Here Member On Sel Hit Own Unit Same Adr) Compare).
Qed.
Theorem final_required:
 RFIMC.nonzero_gprs choices inputs result -> final_rows choices inputs result.
Proof.
 move=> Gpr start u w x older e k Init Log Live Fire Own Member Sel Hit.
 exact (necessary_last Gpr start u w x older e k Init Log Live Fire Own Member Sel Hit
   (issued choices inputs result start _ _ u w x older [::] e k Run Prior0 Init
     (Logic.eq_sym (cats0 _)) Log Live Sel)).
Qed.
Theorem final_exact:earlier_rows choices inputs ->
 (RFIMC.nonzero_gprs choices inputs result <->final_rows choices inputs result).
Proof.
 move=> Before. split;first exact final_required.
 move=> Last.
 have All:selected_reads choices inputs.
 { move=> start xs states u w x older rest e k Init Cut Log Live Fire Own Member Sel Hit.
   destruct rest as [|i rest].
   - rewrite cats0 in Cut. subst xs.
     have [actual [stores [Root [[initial [Started Recorded]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
     have Base:=Init. unfold ProtocolRun.initial_run in Base,Started.
     have Same:=Some_inj (Logic.eq_trans (Logic.eq_sym Base) Started). subst initial.
     have SameLog:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log Recorded. subst stores.
     exact (Last start u w x older e k Init Recorded Live Fire Own Member Sel Hit).
   exact (Before start xs states u w x older i rest e k Init Cut Log Live Fire Own Member Sel Hit). }
 exact (proj2 selected_prefixes All inputs result [::] Run Along (Logic.eq_sym (cats0 _)) (fun _=>iff_refl _)).
Qed.
Theorem exact_sources:
 RFJointCounterPrefix.observed choices inputs <->
 winning choices inputs /\ RFJointSelectedSources.fields choices inputs.
Proof.
 split.
 - move=> Obs. have [Win Policy]:=necessary _ _ _ Run Along Obs.
   exact (conj Win (restore Policy)).
 move=> [Win All].
 exact (RFJointCounterPrefix.sufficient choices inputs result Run Along Front Routes All Prior0 Win).
Qed.
Theorem joint:winning choices inputs ->qualified choices inputs ->
 (RFJointMemoryConsumers.targets choices inputs result <->RFJointMemoryConsumers.remaining choices inputs result).
Proof.
 move=> Win Policy.
 exact (RFJointCounterWinners.joint choices inputs result Run Along Front Routes
    (restore Policy) Prior0 Win).
Qed.
(* Pointwise-to-prefix lifting is essential. A final successful observation
   need not exclude a discrepant earlier write hidden by a later one. *)
Definition family (test:seq (VarOrder.T*seq bits) ->C.execution ->Prop) :=
 forall small ret rest,generated_lo_run choices small=Some ret ->
 lo_assumptions_along choices small ->samples inputs=cat (samples small) rest ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 test small ret.
Theorem pointwise:
 winning choices inputs ->RFJointSelectedSources.fields choices inputs ->
 forall small ret rest,generated_lo_run choices small=Some ret ->
 lo_assumptions_along choices small ->samples inputs=cat (samples small) rest ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 (RFJointMemoryConsumers.targets choices small ret <->RFJointMemoryConsumers.remaining choices small ret).
Proof.
 move=> Win All small ret rest SmallRun SmallAlong Cut First.
 have SmallFields:RFJointSelectedSources.fields choices small.
 { split;first exact (RFJointIRQWindow.memory_fields_cut _ _ _ _ Cut First Fields).
   exact (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ small _ Cut First (proj2 All)). }
 have Full:=RFJointCounterWinners.restore choices inputs result Run Along Front Routes All Prior0 Win.
 exact (RFJointMemoryConsumers.joint choices small ret SmallRun SmallAlong
    (RFJointPrivilegeWindow.front_cut _ _ _ _ Cut First Front)
    (RFJointPrivilegeWindow.routes_cut _ _ _ _ _ Cut First Routes) SmallFields
    (PCStrictCut.windows choices inputs small rest _ Cut First Prior0)
    (RFPortJointBatch.RFJointStrictTickets.covers_cut _ _ _ _ _ Cut First Full)).
Qed.
Theorem exact_family:
 family (RFJointMemoryConsumers.targets choices) <->
 selected_reads choices inputs /\ family (RFJointMemoryConsumers.remaining choices).
Proof.
 split.
 - move=> Rows.
   have Gpr:RFJointCounterPrefix.observed choices inputs.
   { move=> small ret rest SmallRun SmallAlong Cut First.
     exact (proj2 (proj1 (proj1 (proj2 (Rows small ret rest SmallRun SmallAlong Cut First))))). }
   have [Win Policy]:=proj1 exact_prefixes Gpr.
   have All:=restore Policy.
   split;first exact (expand_command Policy).
   move=> small ret rest SmallRun SmallAlong Cut First.
   exact (proj1 (pointwise Win All small ret rest SmallRun SmallAlong Cut First)
     (Rows small ret rest SmallRun SmallAlong Cut First)).
 move=> [Policy Rem] small ret rest SmallRun SmallAlong Cut First.
 have Win:=counter_rows Policy.
 have All:=restore (forget_command _ _ Policy).
 exact (proj2 (pointwise Win All small ret rest SmallRun SmallAlong Cut First)
    (Rem small ret rest SmallRun SmallAlong Cut First)).
Qed.
End All.
End RFJointObservedPrefix.



Definition csr_observed_audit :=
 (@RFJointCSRObserved.at_row,
  @RFJointCSRObservedPorts.ports,
  @RFJointCSRObservedPorts.machine_only,
  @RFJointCSRObservedPorts.necessary_irq,
  @RFJointCSRObservedPorts.required,
  @RFJointGuardOnly.at_row,
  @RFJointGuardOnly.equivalent,
  @RFJointGuardLast.history_iff,
  @RFJointGuardLast.line_iff,
  @RFJointGuardLast.mepc_iff,
  @RFJointGuardLast.mtvec_iff,
  @RFJointObservedPrefix.fields_iff,
  @RFJointObservedPrefix.numerical_iff,
  @RFJointObservedPrefix.necessary,
  @RFJointObservedPrefix.issued,
  @RFJointObservedPrefix.expand_command,
  @RFJointObservedPrefix.counter_rows,
  @RFJointObservedPrefix.selected_prefixes,
  @RFJointObservedPrefix.restore,
  @RFJointObservedPrefix.exact_prefixes,
  @RFJointObservedPrefix.exact_sources,
  @RFJointObservedPrefix.necessary_last,
  @RFJointObservedPrefix.final_required,
  @RFJointObservedPrefix.final_exact,
  @RFJointObservedPrefix.joint,
  @RFJointObservedPrefix.pointwise,
  @RFJointObservedPrefix.exact_family).
Print Assumptions csr_observed_audit.
