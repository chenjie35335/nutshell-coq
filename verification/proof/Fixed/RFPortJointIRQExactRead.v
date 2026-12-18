From NutFixed Require Import RFPortJointIRQReadback.
From NutFixed Require Import RFPortJointIRQSpecialRead.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortJointIRQVisible CSRPortArithmetic CSRPortALU
 CSRPortData CSRPortWindow CSRPortReserved CSRPortIRQMasks CSRPortIRQPolicy CSRPortIRQIntent CSRPortDecode.

From NutFixed Require Import RFPortJointIRQRules RFPortJointScoreBits.
From NutFixed Require Import RFPortJointIRQStep RFPortJointPC CSRPortModeTime CSRPortOpcode CSRPortIRQRoute CSRPortTransactionSlim CSRPortRS1Prior CSRPortWritePolicy.
From NutFixed Require Import CSRPortActiveState CSRPortResetWarm RFPortJointActive EventPortCommit.
From NutFixed Require Import RFPortJointIRQInduction FixedCSRReadPorts FixedCSRXLen CSRPortPlainFrame CSRPortLegalBits.
From NutFixed Require Import CSRPortPermission CSRPortPlainEnable CSRPortIssueEnable CSRPortThreeView.
From NutFixed Require Import RFPortJointIRQOrigin RFPortJointIRQDispatch RFPortJointProjection RFPortJointCSR RFPortJointCSRPrefix
 CSRPortIRQExposure CSRPortIRQFields CSRPortViews FixedCSRReadResult FixedCSRPresence FixedCSRPrefixWires
 CSRPortOldBank CSRPortStatusPolicy RFPortJointScoreBits RFPortJointCycle RFPortJoint CSRPortPlainWalk CSRPortEventRequests.
From NutFixed Require Import CSRPortLog RFPortJointThree CSRPortPlainIdle PCPortRegisters CSRPortEventOwnership CSRPortNoForeign.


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
From NutFixed Require Import RFPortJointDispatch RFPortJointWindow RFPortJointThree
 RFPortJointSelectedAddress RFPortJointCSR RFPortJointOldState RFPortJointWriteAtEX CSRPortPlainRead.
From NutFixed Require Import RFPortJointCSROwner RFPortJointUniform RFPortJointPlainRequest
 CSRPortStored CSRPortUniform.
From NutFixed Require Import RFPortJointSharedOwner RFPortJointVisible.
From NutFixed Require Import RFPortJointAdditional RFPortJointCSRBranch RFPortJointEight
 RFPortJointMisa RFPortJointIdentity RFPortJointIds RFPortJointScope RFPortJointAccess
 CSRPortViews CSRPortIRQFields CSRPortGuardMasks CSRPortPhysical CSRPortEventRequests CSRPortPlainWalk
 RFPortJointIRQOrigin RFPortJointIRQStep.
From NutFixed Require Import RFPortJointCovered RFPortJointInterior RFPortJointTicket RFPortJointSharedOwner.
(* Direct physical read equality, including the reverse implication.
   For every actual selected address, this compares 76944 against the
   matching result port before the GPR forwarding and writeback stages. *)
Module RFJointIRQExactRead.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun
 RFJointIRQLedger RFJointIRQRules RFJointIRQOperands RFJointIRQPrior
 RFJointIRQStep RFJointIRQInduction RFJointIRQClosure RFJointIRQReadback.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Section Replay.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution) (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Hypothesis Valid:RFJoint.proved accept.
Hypothesis Modes:windows choices inputs (mode choices accept).
Theorem read_iff b sup k start xs final rest y w x past:
 initial_run choices inputs start ->samples inputs=xs++rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 RFJointCycle.all_before accept (w::x::past) ->
 Store.acc 78898%num x=addr b sup -> Store.acc 19671%num y=addr b sup ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 (Store.acc 76944%num x=Store.acc (FixedCSRReadPorts.FixedCSRReadPorts.result k) y <->
  residual b sup past (w::x::past)).
Proof.
 move=> Init At Log Earlier Dut Ref Mode.
 have [p [prev [a [u [Older [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [mid [j [m [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Older.
 have Split:samples inputs=p++a::rest by rewrite At Y cat_rcons.
 rewrite (issued_old Init Before b sup Dut) (reported_old Init Log b sup k Ref Mode).
 apply comparison. move=> i N G.
 apply (shifted Run At Log b i).
 have Ready:=checked_prefix _ _ _ _ Run Along Events Valid Modes b i start Init N G _ _ _ _ Older Split Earlier.
 exact (sound _ Valid _ _ _ _ _ _ _ Run Init N _ _ _ _ Older Split Ready).
Qed.
Theorem selected_iff b sup k start xs final rest y w x past:
 initial_run choices inputs start ->samples inputs=xs++rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 RFJointCycle.all_before accept (w::x::past) ->
 Store.acc 78898%num x=addr b sup -> Store.acc 19671%num y=addr b sup ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 (Store.acc 76944%num x=Store.acc (RFJointCSR.output k) y <->
  residual b sup past (w::x::past)).
Proof.
 move=> Init At Log Earlier Dut Ref Mode.
 have E:=read_iff b sup (FixedCSRReadPorts.FixedCSRReadPorts.read k) _ _ _ _ _ _ _ _ Init At Log Earlier Dut Ref Mode.
 have [p [pr [a [v [_ [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Key:addr b sup \in FixedCSRPresence.FixedCSRPresence.keys by destruct b,sup;vm_compute;reflexivity.
 have Other:(FixedCSRPrefixWires.FixedCSRPrefixWires.code == addr b sup)=false by destruct b,sup;vm_compute;reflexivity.
 rewrite -Ref in Key Other. rewrite Y in Mode Key Other E |- *.
 unfold lane_store in Mode,Key,Other,E |- *.
 have Inc:=CSRPortOldBank.CSRPortOldBank.member _ _ Key.
 rewrite (FixedCSRReadResult.FixedCSRReadResult.actual Snap _ Mode Inc Other) in E.
 unfold RFJointCSR.output. rewrite (FixedCSRReadResult.FixedCSRReadResult.readback Snap k Mode Inc Other).
 exact E.
Qed.
Definition ports k y x :=
 (Store.acc 19671%num y=from_nat 12 384 ->
  CSRPortData.CSRPortData.read y 11069%num=CSRPortData.CSRPortData.read x 76565%num) /\
 (Store.acc 19671%num y=from_nat 12 769 ->
  CSRPortData.CSRPortData.read x 76609%num=CSRPortIRQPorts.CSRPortIRQPorts.misa_reset) /\
 (forall b,Store.acc 19671%num y=addr b false ->
  Store.acc 76944%num x=Store.acc (RFJointCSR.output k) y).
Theorem inputs_iff k start xs final rest y w x past:
 initial_run choices inputs start ->samples inputs=xs++rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 RFJointCycle.all_before accept (w::x::past) ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 (ports k y x <-> RFJointIRQConsumer.demand y w x past).
Proof.
 move=> Init At Log Earlier Same Mode Warm.
 have Satp:=RFJointIRQSpecialRead.satp_link Init Log.
 have Misa:=RFJointIRQSpecialRead.misa_link Run Init At Log Warm.
 have IRQ:=fun b (A:Store.acc 19671%num y=addr b false)=>
   selected_iff b false k _ _ _ _ _ _ _ _ Init At Log Earlier (Logic.eq_trans Same A) A Mode.
 split;move=> [T [M Bits]].
 - exact (conj (fun A=>proj1 Satp (T A)) (conj (fun A=>proj1 Misa (M A))
     (fun b A=>proj1 (IRQ b A) (Bits b A)))).
 exact (conj (fun A=>proj2 Satp (T A)) (conj (fun A=>proj2 Misa (M A))
   (fun b A=>proj2 (IRQ b A) (Bits b A)))).
Qed.
End Replay.
End RFJointIRQExactRead.

Module RFJointIRQFootprint.
Import LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun RFJointIRQConsumer RFJointIRQExactRead.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Definition selected_windows choices inputs effects (test:FixedCSRCommon.FixedCSRCommon.form -> Store.t -> Store.t -> Store.t -> seq Store.t -> Prop):=
 forall start xs states u w x older rest,
 initial_run choices inputs start -> samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 forall f lane k,RFJointTicket.footprint u x f -> index lane=RFJointTicket.rd u f -> List.In lane lanes -> selected lane u=Some (RFJointCSR.output k) ->
 wrote (index lane) w=true -> FixedCSRXLen.FixedCSRXLen.rv64 u -> RFJointCycle.all_before effects (w::x::older) -> test k u w x older.
Lemma cut choices inputs effects test small rest :
 samples inputs=cat (samples small) rest ->
 (forall start,initial_run choices small start <-> initial_run choices inputs start) ->
 selected_windows choices inputs effects test -> selected_windows choices small effects test.
Proof.
 move=> Cut Init Need start xs st u w x older tail Begin Split Log Live Fire Own EX.
 refine (Need _ _ _ _ _ _ _ (cat tail rest) (proj1 (Init start) Begin) _ Log Live Fire Own EX).
 by rewrite Cut Split -catA.
Qed.
Section Derive.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution) (effects:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Hypothesis Valid:RFJoint.proved effects.
Hypothesis Modes:windows choices inputs (RFJointIRQClosure.mode choices effects).
Hypothesis Rules:RFJointOtherPrior.rules choices effects inputs.
Definition historical:=selected_windows choices inputs effects (fun _=>demand).
Definition observed:=selected_windows choices inputs effects (fun k u _ x _=>ports k u x).
Hypothesis Owners:RFJointSharedOwner.owners choices inputs.
Theorem equivalent:observed <-> historical.
Proof.
 split;move=> All start xs states u w x older rest Init Seq Log Live Fire Own EX f lane k Common Index In Sel Hit Mode Prior;
 have [Warm [Unit NZ]]:=RFJointSharedOwner.recovered _ _ _ _ _ _ _ _ _ _ _ lane k Run Owners Init Seq Log In Sel Fire;
 have Aligned:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ lane k Run Init Seq Log Sel NZ;
 have E:=inputs_iff _ _ _ _ Run Along Events Valid Modes k _ _ _ _ _ _ _ _ Init Seq Log Prior Aligned Mode Warm;
 have H:=All _ _ _ _ _ _ _ _ Init Seq Log Live Fire Own EX f lane k Common Index In Sel Hit Mode Prior.
 - exact (proj1 E H).
 exact (proj2 E H).
Qed.
Theorem transfer base loads:
 historical ->
 RFJointDispatch.single choices inputs (request effects base loads) ->
 RFJointDispatch.single choices inputs (RFJointOldState.guarded (RFJointOldState.requests base loads) effects).
Proof.
 move=> Needed Ledger.
 apply (RFJointPlainRequest.reduce _ _ _ _ _ _ Run).
 move=> start xs states u w x older rest Init Seq Log Live Fire Own EX.
 have [f [Common Route]]:=Ledger _ _ _ _ _ _ _ _ Init Seq Log Live Fire Own EX.
 exists f. split;first exact Common.
 move=> lane In Index Hit Mode Prior.
 have [A|[B|[[_ [_ Csr]]|[k [y [tail [Eq [Sel Clear]]]]]]]]:=Route lane In Index Hit Mode Prior.
 - by left.
 - by right;left.
 - by right;right;left.
 injection Eq as X Y. subst y tail.
 have [Warm [Unit NZ]]:=RFJointSharedOwner.recovered _ _ _ _ _ _ _ _ _ _ _ lane k
    Run Owners Init Seq Log In Sel Fire.
 have Aligned:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ lane k Run Init Seq Log Sel NZ.
 have Need:=Needed _ _ _ _ _ _ _ _ Init Seq Log Live Fire Own EX f lane k Common Index In Sel Hit Mode Prior.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Cases:RFJointVisible.known lane u w (x::older) \/ banked lane u x \/ RFJointCSRBranch.pending x u.
 { rewrite U in Sel |- *. exact (partition (RFStorage.snapshot uv) k lane w x older Sel). }
 right. right.
 case:Cases=>[[op [Selected [[r Adr]|[r Adr]]]]|[[op [z [Selected [Adr Bound]]]]|Other]].
 - right. exists op,r. exact (conj Selected (conj Unit (conj Adr NZ))).
 - left. split;first by move=> q;rewrite Adr;exact (RFJointVisible.distinct r q).
   have Source:=uniform _ _ _ _ Run Rules Init Seq Log Prior Warm Aligned Mode Need r Adr.
   exact (RFJointCSR.commit _ _ _ _ op x Selected Hit Own Unit Source).
 - left. split;first by move=> q;rewrite Adr;exact (RFJointAdditional.different z q).
   have Source:=additional _ _ _ _ Run Along Events Valid Modes Rules Init Seq Log Prior Warm Aligned Mode Need z Adr Bound.
   exact (RFJointCSR.commit _ _ _ _ op x Selected Hit Own Unit Source).
 exact (False_ind _ (Clear Other)).
Qed.
End Derive.
End RFJointIRQFootprint.

Definition irq_exact_read_audit :=
 (@RFJointIRQExactRead.read_iff,
  @RFJointIRQExactRead.selected_iff,
  @RFJointIRQExactRead.inputs_iff,
  @RFJointIRQFootprint.cut,
  @RFJointIRQFootprint.equivalent,
  @RFJointIRQFootprint.transfer).
Print Assumptions irq_exact_read_audit.
