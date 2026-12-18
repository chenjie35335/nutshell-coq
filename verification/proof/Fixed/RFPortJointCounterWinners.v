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
Module RFJointCounterReplay.
Import RFJointCounterWindow RFLocalStep RFObservation ReferenceLayout CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 RFJointSignatureOne RFJointDestination RFJointISACatalog RFJointTicket RFJointCounterEdges.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Definition aligned c w x past :=
 nbits.NBitsDef.low 64 (RFJointCounterReference.chronological (match c with Cycle=>true|Instret=>false end) (w::x::past))=
 nbits.NBitsDef.low 64 (match c with Cycle=>RFJointCounterArithmetic.count DCycle past|Instret=>RFJointCounterDUT.retired past end).
Lemma iff_of_eq (P Q:Prop) : P=Q -> (P<->Q).
Proof. move=> ->. exact (iff_refl _). Qed.
Arguments iff_of_eq {P Q}.
Lemma window choices inputs start xs states u w x past c:
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::past) ->
 (coincides c x u <-> aligned c w x past).
Proof.
 move=> Init Log.
 have [p [s [i [v [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [t [j [r [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 unfold ProtocolRun.initial_run in Init.
 have Ref:=RFJointCounterPins.previous _ _ _ _ _ _ _ (match c with Cycle=>RCycle|Instret=>RInstret end) Init Log.
 have Dut:=RFJointCounterPins.previous _ _ _ _ _ _ _ (match c with Cycle=>DCycle|Instret=>DInstret end) Init Old.
 have [a [b [d [view [Past _]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 destruct c;unfold aligned,coincides;cbn [ref_register ex_register reg] in Ref,Dut |- *;rewrite Ref Dut.
 - exact (iff_of_eq (f_equal2 (@eq bits)
    (f_equal (nbits.NBitsDef.low 64) (RFJointCounterReference.actual _ _ _ _ _ _ true Init Tail))
    (f_equal (nbits.NBitsDef.low 64) (RFJointCounterArithmetic.counts _ _ _ _ _ _ DCycle Init Past)))).
 - exact (iff_of_eq (f_equal2 (@eq bits)
    (f_equal (nbits.NBitsDef.low 64) (RFJointCounterReference.actual _ _ _ _ _ _ false Init Tail))
    (f_equal (nbits.NBitsDef.low 64) (RFJointCounterDUT.actual _ _ _ _ _ _ Init Past)))).
Qed.
Definition windows choices inputs:=
 forall start xs states u w x older rest row,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 writer u=Some row -> rd u (RFJointDestinationISA.format u)<>0 ->
 forall k, csr (row_data row)=Some k -> FixedCSRAllowed.FixedCSRAllowed.invalid u k=false ->
 forall c, Store.acc 19671%num u=addr c -> aligned c w x older.
Theorem exact_windows choices inputs:
 RFJointCoverage.covers choices inputs RFJointCoverage.required <-> windows choices inputs.
Proof.
 split;move=> H start xs states u w x older rest row Init Cut Log Live Fire Own En Win Rd k Op Legal c Adr;
 have Iff:=window choices inputs start xs states u w x older c Init Log.
 - exact (proj1 Iff (H start xs states u w x older rest row Init Cut Log Live Fire Own En Win Rd k Op Legal c Adr)).
 - exact (proj2 Iff (H start xs states u w x older rest row Init Cut Log Live Fire Own En Win Rd k Op Legal c Adr)).
Qed.
Theorem observed choices inputs result start u w x past e k c state :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 logged choices start (samples inputs) (C.final_state result) (u::w::x::past) ->
 C.state_at [::] (C.final_state result)=Some state ->
 List.In e lanes ->
 enabled (target (path e)) choices (R.observation_phase inputs) state ->
 selected e u=Some (RFJointCSRForm.output k) ->
 wrote (index e) w=true -> RFCommit.owner (x::past)=Some x ->
 Store.acc 8279%num w=from_nat 3 3 ->
 Store.acc 78898%num x=Store.acc 19671%num u ->
 Store.acc 19671%num u=RFJointCounterWindow.addr c ->
 (property (target (path e)) choices (R.observation_phase inputs) (C.final_state result)
  <-> aligned c w x past).
Proof.
 move=> Run Init Log Root Member On Sel Hit Own Unit Aligned Adr.
 exact (iff_trans (RFJointCounterObservation.at_row choices inputs result start u w x past e k c state
    Run Init Log Root Member On Sel Hit Own Unit Aligned Adr)
  (window choices inputs start _ _ u w x past c Init Log)).
Qed.
End RFJointCounterReplay.


Module RFJointCounterStrict.
Import RFJointIRQWindow.


Import LoRunPrefixSamples.LoRunPrefixSamples CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCPulse.CSRPortPCPulse CSRPortData.CSRPortData CSRPortEventTrace.CSRPortEventTrace
 CSRPortEventPacked.CSRPortEventPacked CSRPortReturnActive.CSRPortReturnActive
 RFJointPrivilegeWindow RFJointIRQStrictTickets RFJointEventStall RFJointService.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.
(* The missing obligation is permitted on strictly shorter inputs only. *)
Definition short choices inputs :=
 forall small z rest,samples inputs=cat (samples small) (z::rest) ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 RFJointCoverage.covers choices small RFJointCoverage.required.
Lemma short_cut choices inputs small rest:
 samples inputs=cat (samples small) rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 short choices inputs -> short choices small.
Proof.
 move=> Cut First H tiny z more Cut0 I.
 apply (H tiny z (more++rest)).
 - by rewrite Cut Cut0 -catA.
 move=> start. exact (iff_trans (I start) (First start)).
Qed.
Section Last.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Regions:RFJointIRQReplayHistory.fields choices inputs.
Hypothesis EarlierEvents:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
  (RFJointEventStall.earlier choices inputs).
Hypothesis Reads:RFJointIRQFootprint.historical choices inputs RFJointJumpBase.effects.
Hypothesis Windows:short choices inputs.
Lemma last_mode start prefix prev a s0 b s1 c final past
 (v:edge_view choices (F.Cycle (size prefix)) prev a s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix a))) s0 b s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix a) b))) s1 c final) :
 let p:=rcons (rcons prefix a) b in
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=rcons p c ->
 RFObservation.logged choices start prefix prev past ->
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] prev a false=Some s0 ->
 R.eval_module choices (F.Cycle (size (rcons prefix a))) 1 [::lo_module_0] 0%num [::] s0 b false=Some s1 ->
 R.eval_module choices (F.Cycle (size p)) 1 [::lo_module_0] 0%num [::] s1 c false=Some final ->
 active (lane_store u) 11610%num=true ->
 Store.acc 76658%num (lane_store v)=Store.acc 19164%num (lane_store u).
Proof.
 move=> p Init Split Pre EX Mid WB Live.
 have Cut:samples inputs=cat p [::c] by rewrite Split -cats1.
 have Nonempty:p<>[::].
 { move=> Nil. have Eq:=f_equal (@size C.sample) Nil. by rewrite /p size_rcons in Eq. }
 have [tiny [ret [TinyRun [TinyAlong [TinySamples First]]]]]:=
   PCStrictCut.prefix choices inputs result p [::c] Run Along Cut Nonempty.
 have Joined:samples inputs=cat (samples tiny) [::c] by rewrite TinySamples.
 have Head:=front_cut _ _ _ _ Joined First Front.
 have LocalRoutes:=routes_cut _ _ _ _ _ Joined First Routes.
 have Fields:=fields_cut _ _ _ _ Joined First Regions.
 have All:=earlier_cut choices inputs tiny c [::] Joined First EarlierEvents.
 have Counter:=Windows tiny c [::] Joined First.
 have Cases:=cases_before choices tiny ret TinyRun TinyAlong Head LocalRoutes Fields
   (RFJointEventStall.strict _ _ All).
 have Tickets:=dispatch choices tiny ret TinyRun TinyAlong Head LocalRoutes Fields All (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ tiny _ Joined First Reads) Counter.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Pre EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ _ _ _ A Mid (view_root w).
 have Full:=RFObservation.append _ _ _ _ _ _ _ _ B WB (view_root u).
 have EndTiny:samples tiny=cat p [::] by rewrite cats0.
 have Earlier:=PCStrict.history RFJointJumpBase.effects RFJointJumpBase.valid choices tiny ret
   TinyRun TinyAlong Head Cases Tickets start p s1 _ (proj2 (First start) Init) B [::] EndTiny.
 have Current:=cases_before choices inputs result Run Along Front Routes Regions EarlierEvents.
 have Source:=PCStrict.step RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result
   Run Along Front Current.
 have Traps:=CSRPortIFUFuture.CSRPortIFUActual.traps choices inputs Along.
 have Fragments:=ScopeIFUConflicts.derive choices inputs result Run Traps Front.
 have Issue:=ScopeIFUSuccessor.issue choices inputs result Run Traps Fragments.
 have Fire:fires (lane_store w)=true by rewrite -(proj1 (pulse w u)).
 have EndFull:samples inputs=cat (rcons p c) [::] by rewrite cats0.
 exact (proj1 (before_edge choices inputs Regions EarlierEvents
   start prefix final [::] past prev a s0 b s1 c v w u Init EndFull Pre EX Mid WB Full Earlier Fire
   inputs result Run Along Split (fun _=>iff_refl _) Issue Source)).
Qed.
End Last.
Section Trajectory.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Regions:RFJointIRQReplayHistory.fields choices inputs.
Hypothesis Requests:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (request choices).
Hypothesis Reads:RFJointIRQFootprint.historical choices inputs RFJointJumpBase.effects.
Hypothesis Windows:short choices inputs.
Definition bounded n :=
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
   (fun start p a b c x y=>size p<=n -> observed choices start p a b c x y).
Lemma restricted n small rest :
 samples inputs=cat (samples small) rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 size (samples small)<=n.+1 -> bounded n ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices small (RFJointEventStall.earlier choices small).
Proof.
 move=> Cut First Length Steps start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB Short.
 have Bound:=leq_trans Short Length.
 exact (PCStrictCut.windows choices inputs small rest _ Cut First Steps
   start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB Bound).
Qed.

Lemma current_frame n start xs i j k tail prev s0 s1 s2 q past
 (v:edge_view choices (F.Cycle (size xs)) prev i s0)
 (w:edge_view choices (F.Cycle (size xs).+1) s0 j s1)
 (u:edge_view choices (F.Cycle (size xs).+2) s1 k s2) :
 bounded n ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs (i::j::k::tail) ->
 ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev i false=Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 j false=Some s1 ->
 R.eval_module choices (F.Cycle (size xs).+2) 1 [::lo_module_0] 0%num [::] s1 k false=Some s2 ->
 size (rcons (rcons (rcons xs i) j) k)<=n.+1 ->
 RFObservation.logged choices start (rcons (rcons (rcons xs i) j) k) s2
   (lane_store u::q::lane_store v::past) ->
 active (lane_store u) 11610%num=true ->
 RFObservation.logged choices start xs prev past /\ Store.acc 76658%num (lane_store v)=Store.acc 19164%num (lane_store u).
Proof.
 move=> IH Init Seq Trace EX Mid WB Bound History Live.
 split.
 {
   have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
   have [older [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
   have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
   have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
   have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
   have Eq0:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ History D.
   have Same:past=older:=f_equal (fun h:seq Store.t=>behead (behead (behead h))) Eq0.
   subst past.
   exact Old. }
 pose prefix:=rcons (rcons (rcons xs i) j) k.
 have Split:samples inputs=cat prefix tail by rewrite Seq /prefix !cat_rcons.
 have Nonempty:prefix<>[::].
 { move=> Nil. have Eq:=f_equal (@size C.sample) Nil. by rewrite /prefix size_rcons in Eq. }
 have [small [out [SmallRun [SmallAlong [Eq First]]]]]:=
   PCStrictCut.prefix choices inputs result prefix tail Run Along Split Nonempty.
 have Cut:samples inputs=cat (samples small) tail by rewrite Eq.
 have Earlier:=restricted n small tail Cut First ltac:(by rewrite Eq) IH.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [older [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have Mode:=last_mode choices small out SmallRun SmallAlong
    (front_cut _ _ _ _ Cut First Front) (routes_cut _ _ _ _ _ Cut First Routes)
    (fields_cut _ _ _ _ Cut First Regions) Earlier (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ small _ Cut First Reads) (short_cut _ _ _ _ Cut First Windows)
    start xs prev i s0 j s1 k s2 older v.
 cbv zeta in Mode. rewrite !size_rcons in Mode.
 exact (Mode w u (proj2 (First start) Init) Eq Old EX Mid WB Live).
Qed.
Lemma induction_step n:bounded n.
Proof.
 induction n as [|n IH].
 - move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB.
   by rewrite !size_rcons.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB Bound q past History Live.
 have [[Blocked [Access Rest]] _]:=Requests _ _ _ _ _ _ _ _ _ _ v w u
     Init Seq Trace EX Mid WB q past History Live.

 have [PastLog Mode]:=current_frame n start xs i j k tail prev s0 s1 s2 q past v w u
    IH Init Seq Trace EX Mid WB Bound History Live.
 have Frontier:RFJointEventOverride.reserved (lane_store v) ->
     silent (origin past) /\ RFJointAccessPC.allowed (origin past).
 { move=> Reserved. have [Gate PC]:=Blocked Reserved.
   exact (conj (proj2 (RFJointIRQSource.packet _ _ _ _ _ PastLog) Gate) PC). }
 have Tag:=RFJointIPFWires.visible choices inputs result Run start xs i j k tail prev s0 s1 s2 past
    v w u Init Seq PastLog EX Live.
 have FetchOn:active (lane_store u) 75730%num=true:=
   proj2 (RFJointFetchCondition.iff_success (RFStorage.snapshot u)) (proj1 Rest).
 have Boundary:=proj2 (RFJointIPFWires.boundary choices (lane_store v) (origin past)
    (RFStorage.snapshot u) Live Tag) FetchOn.
 have Illegal:=proj2 (csr_window choices inputs result start xs i j k tail prev s0 s1 s2 past q
    v w u Run Along Init Seq Trace PastLog EX WB History Live Frontier Boundary Mode) Access.
 have Mem:=RFJointLatePacket.restore choices inputs start xs i j k tail prev s0 s1 s2 past v w u
   Init Along Seq PastLog Live
   (proj2 (RFJointMemoryPhase.window choices inputs start xs i j k tail prev s0 s1 s2 past v w u
      Init Along Seq PastLog Live)
      (proj2 (RFJointDataConditions.actual (RFStorage.snapshot u) (lane_store v) past Live) (proj2 Rest))).
 refine (conj Frontier (conj Illegal (conj _ (conj Boundary Mem)))).
 have Missing:exceptional (lane_store v) (lane_store u) (origin past)=false ->
    service (lane_store v) (lane_store u).
 { move=> Off. apply (from_instruction choices inputs start xs i j k prev s0 s1 s2 past q v w u
     Init Trace EX Mid WB History Live Frontier Boundary).
   by rewrite Off. }
 split.
 - case Edge:(exceptional (lane_store v) (lane_store u) (origin past)).
   + apply (proj2 (collision _ _ _ Edge (right_word v))).
     have Clear:CSRPortEventClear.CSRPortEventClear.pass (origin past).
     { have Packet:silent (origin past) /\ CSRPortEventPacket.CSRPortEventPacket.value CSRPortEventQueueRead.CSRPortEventQueueRead.Flag26 (origin past)=false /\ CSRPortEventPacket.CSRPortEventPacket.value CSRPortEventQueueRead.CSRPortEventQueueRead.Flag15 (origin past)=false.
       { case:(RFJointEventOverride.classify _ _ _ _ _ _ Init PastLog _ _ _ v)=>[Forced|Done];last exact Done.
         have [Quiet PC]:=Frontier Forced.
         exact (conj Quiet (conj (proj1 (RFJointAccessPC.boundary _ _ _ _ _ PastLog) PC) Tag)). }
       move:Packet. case:(origin past)=>[[pkt p]|];last exact (fun _=>Logic.I).
       move=> [Quiet Rest0]. split;first by rewrite Quiet.
       exact Rest0. }
     have [Ready _]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u Live.
     have /andP [/andP [_ Fault] _]:=Edge.
     rewrite (CSRPortFetchPage.CSRPortFetchPage.actual (RFStorage.snapshot u)) Live FetchOn in Fault.
     have A:=RFObservation.append _ _ _ _ _ _ _ _ PastLog EX (view_root v).
     apply RFJointShortEven.address.
     refine (RFJointForcedArrival.even _ _ _ _ _ _ _ _ _ v Init PastLog A Ready _ Clear).
     rewrite Tag. exact Fault.
   have Good:=Missing Edge.
   case H:(hit (lane_store v) (lane_store u));first exact (proj1 (Good H)).
   rewrite /hit in H.
   move:H. case:(selects (lane_store v) 1 0);case:(selects (lane_store v) 1 1);
    case:(active (lane_store u) 59887%num);case:(breaks (lane_store u));by [].
 move=> Quiet. unfold CSRPortEventRequests.CSRPortEventRequests.high_quiet in Quiet.
 have [NoIll NoPage]:=proj1 (Bool.orb_false_iff _ _) Quiet.
 have Off:exceptional (lane_store v) (lane_store u) (origin past)=false.
 { unfold exceptional.
   case Br:(breaks (lane_store u));first by rewrite /= andbF.
   have Break:=proj1 (RFJointService.reference (RFStorage.snapshot u) Live).
   have Match:=RFJointIllegalOrigin.restore _ _ _ _ _ _ Init PastLog _ _ _ v _ _ _ _ u EX Illegal
      (conj (Logic.eq_trans Break Br) NoPage).
   rewrite NoIll in Match.
   have Clear:=proj2 (proj1 (Bool.orb_false_iff _ _) Match).
   by rewrite Clear NoPage andbF. }
 exact (same_mode _ _ Mode (Missing Off)).
Qed.
Theorem events:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (observed choices).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB.
 exact (induction_step (size (rcons (rcons (rcons xs i) j) k)) start xs i j k tail prev s0 s1 s2
   v w u Init Seq Trace EX Mid WB (leqnn _)).
Qed.

End Trajectory.
Section EarlierReads.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Fields:RFJointIRQWindow.fields choices inputs.
Hypothesis Requests:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (prior_request choices).
Hypothesis Reads:RFJointIRQFootprint.historical choices inputs RFJointJumpBase.effects.
Hypothesis Windows:short choices inputs.
Definition limited n := CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
 (fun start p a b c x y=>size p<=n -> request choices start p a b c x y).
Lemma limit_cut n tiny rest :
 samples inputs=cat (samples tiny) rest ->
 (forall start,ProtocolRun.initial_run choices tiny start <-> ProtocolRun.initial_run choices inputs start) ->
 size (samples tiny)<=n -> limited n ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices tiny (request choices).
Proof.
 move=> Cut First Length IH start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB.
 have Bound:size (rcons (rcons (rcons xs i) j) k)<=size (samples tiny).
 { by rewrite Seq mathcomp.ssreflect.seq.size_cat !size_rcons -addn3 leq_add2l. }
 exact (PCStrictCut.windows choices inputs tiny rest _ Cut First IH
   start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB (leq_trans Bound Length)).
Qed.
Lemma all_short n:limited n.
Proof.
 induction n as [|n IH].
 - move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB.
   by rewrite !size_rcons.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB Bound q past Log Live.
 have [Blocked [Legal [Fetch Data]]]:=Requests _ _ _ _ _ _ _ _ _ _ v w u
    Init Seq Trace EX Mid WB q past Log Live.
 pose p:=rcons (rcons xs i) j.
 have Split:samples inputs=cat p (k::tail) by rewrite Seq /p !cat_rcons.
 have Nonempty:p<>[::].
 { move=> Nil. have E:=f_equal (@size C.sample) Nil. by rewrite /p size_rcons in E. }
 have [tiny [ret [TinyRun [TinyAlong [TinySamples First]]]]]:=
   PCStrictCut.prefix choices inputs result p (k::tail) Run Along Split Nonempty.
 have Cut:samples inputs=cat (samples tiny) (k::tail) by rewrite TinySamples.
 have Length:size (samples tiny)<=n.
 { rewrite TinySamples. rewrite size_rcons in Bound. exact Bound. }
 have Rq:=limit_cut n tiny _ Cut First Length IH.
 have LocalFields:=RFJointIRQWindow.memory_fields_cut _ _ _ _ Cut First Fields.
 have Region:=RFJointIRQWindow.regions choices tiny ret TinyRun TinyAlong LocalFields Rq.
 have Head:=front_cut _ _ _ _ Cut First Front.
 have LocalRoutes:=routes_cut _ _ _ _ _ Cut First Routes.
 have Counter:=Windows tiny k tail Cut First.
 have All:=RFJointIRQWindow.events choices tiny ret TinyRun TinyAlong Head LocalRoutes Region Rq (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ tiny _ Cut First Reads) Counter.
 have Cases:=cases_before choices tiny ret TinyRun TinyAlong Head LocalRoutes Region
   (RFJointEventStall.strict _ _ All).
 have Tickets:=dispatch choices tiny ret TinyRun TinyAlong Head LocalRoutes Region All (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ tiny _ Cut First Reads) Counter.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [older [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Unique:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log D.
 have Eq:q::lane_store v::past=lane_store w::lane_store v::older:=
   f_equal (fun h:seq Store.t=>behead h) Unique.
 have EndTiny:samples tiny=cat p [::] by rewrite cats0.
 have Earlier:=PCStrict.history RFJointJumpBase.effects RFJointJumpBase.valid choices tiny ret
   TinyRun TinyAlong Head Cases Tickets start p s1 _ (proj2 (First start) Init) B [::] EndTiny.
 rewrite -Eq in Earlier.
 have Base:=RFJointDataBase.old_values RFJointJumpBase.effects RFJointJumpBase.valid
   choices _ start _ s2 (lane_store u) (q::lane_store v::past) Init Log Earlier.
 have HeadLog:RFObservation.logged choices start xs prev past.
 { have E:past=older:=f_equal (fun h:seq Store.t=>behead (behead h)) Eq.
   by rewrite E. }
 have Slot:q=lane_store w:=f_equal (fun h:seq Store.t=>head (lane_store w) h) Eq.
 subst q.
 have LogX:=RFObservation.append _ _ _ _ _ _ _ _ HeadLog EX (view_root v).

 have [Unit Good]:=RFJointIssuedAlignment.anchored v w u _ start _ past Init Log Live xs HeadLog LogX.
 have AllRows: RFJointIssuedAlignment.classified past=true ->
   forall load r,List.In r (MemoryLaneReports.MemoryLaneReports.bank load) ->
   is_zero (Store.acc (RFPortJointReportRows.RFJointReportRows.decode r) (lane_store u))=false ->
   RFJointPageHistory.write (lane_store v)= ~~load /\
   (Store.acc 8356%num (lane_store v)=RFJointDataBase.base (lane_store u) r /\
    RFLoadIssue.held (lane_store v)=Store.acc 52564%num (lane_store u)) /\
   RFJointIssuedAlignment.aligned (lane_store w) (lane_store v) past=
     RFJointOffsetAddress.aligned
       (RFJointDataBase.before (lane_store w::lane_store v::past) (lane_store u)) (lane_store u) r.
 { move=> On load r In Hit.
   have SX:=RFStorage.snapshot v. have SY:=RFStorage.snapshot u.
   have U:Store.acc 8367%num (lane_store v)=from_nat 3 1.
   { apply/eqP. exact (Logic.eq_trans (Logic.eq_sym Unit) On). }
   have K:=N.all_list_member _ _ _ _ (RFJointOffsetAddress.checked load) In.
   have [Real _]:=MemoryLaneDecode.MemoryLaneDecode.unique SY _ K Hit.
   have [I _]:=CSRPortThreeView.CSRPortThreeView.committed v w u (negbTE Live) Real.
   change (Store.acc 19145%num (lane_store u)=
     CSRPortThreeView.CSRPortThreeView.payload (Store.acc 76035%num (lane_store v))) in I.
   have Word:Store.acc 19145%num (lane_store u)=nbits.NBitsDef.low 32 (Store.acc 8408%num (lane_store v)).
   { rewrite I. unfold lane_store.
     rewrite (path_value SX _ _ _ _ EventPortSignals.EventPortSignals.dut).
     rewrite /CSRPortThreeView.CSRPortThreeView.payload -(@low_as_extract 32 _ Logic.eq_refl)
       !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
     by rewrite (low_low _ (leqnn 32)) (low_low _ (Logic.eq_refl true:32<=64)). }
   split;first exact (proj2 (RFJointAccessSize.amount v SY _ start _ past Init LogX U Word load r In Hit)).
   have [Sources [Offset _]]:=RFJointMemoryInputs.actual v w u _ start _ past _ Init Log Earlier Live U Word K Hit xs HeadLog LogX.
   split;first exact (conj (Logic.eq_trans (Sources load r In Logic.eq_refl) (Logic.eq_sym (Base r))) Offset).
   have AgreeSize:=RFJointAccessSize.agreement v SY _ start _ past Init LogX U Word load r
       (lane_store w) In Hit (Sources load r In Logic.eq_refl) Offset.
   have Imm:=RFJointOffsetPacket.actual SY _ K Live Hit.
   rewrite Good AgreeSize.
   unfold RFJointDataBase.aligned,RFJointDataBase.sum3,RFJointDataBase.offset,
      RFJointOffsetAddress.aligned,RFJointOffsetAddress.sum3.
   by rewrite Imm (low_low _ (Logic.eq_refl true:3<=64)). }
 have Tag:=RFJointIPFWires.visible choices inputs result Run start xs i j k tail prev s0 s1 s2 past
   v w u Init Seq HeadLog EX Live.
 have Fetched:=proj2 (RFJointFetchCondition.iff_success (RFStorage.snapshot u)) Fetch.
 have Clean:=RFJointNoATrace.source choices inputs start xs (i::j::k::tail) _ _ _ _ v Init Along Seq Trace.
 have Stack:forall f pkt,RFCSRPush.issued f past=Some (pkt,true) -> RFJointStackPacket.admissible pkt.
 { move=> f pkt Push. exact (RFJointStackPacket.issued _ _ _ Init Along _ _ _ _ Push _ _ _ HeadLog Seq). }
 have Classify:=RFJointMemoryClass.equivalent v w u _ start _ past Init HeadLog LogX Live Tag Blocked Fetched Clean Stack.
 have Minimal:=proj1 (RFJointPageScope.reduce (RFJointDataBase.before (lane_store w::lane_store v::past) (lane_store u)) (lane_store w) past choices _ start xs _ _ _ _ v (lane_store u) Init Trace Classify) Data.
 have Correspond:=RFJointPageHistory.direction choices inputs start Init Along xs (i::j::k::tail)
   prev past _ _ _ v Seq HeadLog.
 have Pulse:=RFJointPageCommit.observed choices inputs start xs i j k tail prev s0 s1 s2 past
   v w u Init Along Seq HeadLog (negbTE Live) Unit.
 have Pair:=proj2 (RFJointPageReduce.restore _ _ _ _ _ Pulse Correspond
   (fun A load r In Hit=>proj1 (AllRows A load r In Hit))) Minimal.
 have Previously:=proj2 (RFJointAccessReduce.restore _ _ _ _ _
   (fun A load r In Hit=>proj2 (proj2 (AllRows A load r In Hit)))) Pair.

 have Wake:=RFJointIssuedAlignment.expand v w u _ start _ past Init Log Live
   (RFJointDataBase.before (lane_store w::lane_store v::past) (lane_store u)) xs HeadLog LogX.
 have Expand:=RFJointDataDirection.expand (RFJointDataBase.before (lane_store w::lane_store v::past) (lane_store u))
    choices inputs start xs i j k tail prev s0 s1 s2 past v w u Init Along Seq HeadLog Live EX.
 have Issued:=RFJointPhysicalLow.issued choices inputs start xs i j k tail prev s0 s1 s2 past
    v w u Init Along Seq HeadLog Live.
 have ByWord:=RFJointOffsetAddress.expand (RFStorage.snapshot u)
    (RFJointDataBase.before (lane_store w::lane_store v::past) (lane_store u)) Live (lane_store v) past Issued.
 split;last first.
 { have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed _ _ _ _ _ _ _ _ v Init Along Seq Trace.
   refine (RFJointFaultAddress.from_issue v (RFStorage.snapshot u) Idle _).
   move=> load r In Hit.
   have At:RFPortJointReportRows.RFJointReportRows.decode r \in RFJointMemoryClass.gates.
   { apply N.list_in_to_mem. apply List.in_map. apply List.in_or_app.
     destruct load;[by left|by right]. }
   have Active:=Logic.eq_trans Classify (RFJointMemoryClass.picked _ _ At Hit).
   exact (proj1 (proj2 (AllRows Active load r In Hit))). }
 split;first exact Blocked. split;first exact Legal. split;first exact Fetch.
 exact (proj2 (RFJointDataConditions.switch _ _ (lane_store v) (lane_store u) past Base)
    (proj1 Expand (proj1 ByWord (proj1 Wake Previously)))).
Qed.
Theorem restore_bases:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (request choices).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB.
 exact (all_short (size (rcons (rcons (rcons xs i) j) k)) start xs i j k tail prev s0 s1 s2
   v w u Init Seq Trace EX Mid WB (leqnn _)).
Qed.
End EarlierReads.
End RFJointCounterStrict.

Module RFJointCounterWinners.
Import LoRunPrefixSamples.LoRunPrefixSamples CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 RFJointTicket RFJointDestination RFJointSignatureOne RFJointCounterWindow RFJointISACatalog
 RFJointIRQStrictTickets RFJointCounterStrict.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module lanes writes.
Definition winning choices inputs:=
 forall start xs states u w x older rest row k c e,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 writer u=Some row -> rd u (RFJointDestinationISA.format u)<>0 ->
 csr (row_data row)=Some k -> FixedCSRAllowed.FixedCSRAllowed.invalid u k=false ->
 Store.acc 19671%num u=addr c ->
 List.In e lanes -> index e=rd u (RFJointDestinationISA.format u) ->
 selected e u=Some (RFJointCSRForm.output k) -> wrote (index e) w=true ->
 Store.acc 8279%num w=from_nat 3 3 ->
 Store.acc 78898%num x=Store.acc 19671%num u ->
 RFJointCounterReplay.aligned c w x older.
Lemma weaken choices inputs:
 RFJointCoverage.covers choices inputs RFJointCoverage.required -> winning choices inputs.
Proof.
 move=> H start xs states u w x past rest row k c e Init Cut Log Live Fire Own EX Writer NZ K Legal Addr _ _ _ _ _ _.
 exact (proj1 (RFJointCounterReplay.window choices inputs start _ _ _ _ _ _ c Init Log)
    (H start xs states u w x past rest row Init Cut Log Live Fire Own EX Writer NZ k K Legal c Addr)).
Qed.
Lemma range b:size b=5 -> to_nat b<32.
Proof. move=> W. have B:=to_nat_bounded b. rewrite W in B. exact B. Qed.
Lemma destination_lane u f:rd u f<>0 ->exists e,List.In e lanes /\ index e=rd u f.
Proof.
 move=> NZ. have Bound:rd u f<32.
 { destruct f.
   - reflexivity.
   - reflexivity.
   - reflexivity.
   - exact (range _ (size_extract 11 7 _)).
   - apply (range (extract 4 2 (Store.acc 19145%num u)++[::true;false])).
     by rewrite mathcomp.ssreflect.seq.size_cat size_extract.
   apply (range (extract 9 7 (Store.acc 19145%num u)++[::true;false])).
   by rewrite mathcomp.ssreflect.seq.size_cat size_extract. }
 have H:rd u f \in map index lanes.
 { rewrite ReferenceLayout.indices mem_iota. apply/andP. split;last exact Bound.
   by rewrite lt0n (introF eqP NZ). }
 have in_nat (a:nat) (xs:seq nat):a \in xs -> List.In a xs.
 { elim:xs=>[|h t IH] //=. rewrite inE. move/orP=>[/eqP ->|D];[by left|right; exact (IH D)]. }
 have [e [Id Member]]:=proj1 (List.in_map_iff index lanes _) (in_nat _ _ H).
 exists e. exact (conj Member Id).
Qed.

Definition trivial (_:VarOrder.T) (_ _:Store.t) (_:seq Store.t):Prop:=True.
Lemma real choices inputs result start xs states u w x older rest row k:
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 CSRPortModeTime.CSRPortModeTime.windows choices inputs CSRPortBranchHistory.CSRPortBranchHistory.source ->
 RFJointSharedOwner.owners choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 writer u=Some row -> rd u (RFJointDestinationISA.format u)<>0 ->
 csr (row_data row)=Some k ->
 exists e,List.In e lanes /\ index e=rd u (RFJointDestinationISA.format u) /\
 selected e u=Some (RFJointCSRForm.output k) /\ wrote (index e) w=true /\
 Store.acc 8279%num w=from_nat 3 3 /\ Store.acc 78898%num x=Store.acc 19671%num u.
Proof.
 move=> Run Along Paths Events Init Cut Log Live Fire Own EX Writer NZ K.
 have All:RFJointFrontActual.coverage choices inputs trivial.
 { move=> st p s y z a t r b I C L V F O E W. exact Logic.I. }
 have Open:=RFJointFrontActual.derive choices inputs trivial result Run Along Paths Events All.
 have Signal:=RFJointFrontExpanded.reduce choices inputs (RFJointFrontActual.issue trivial) result Run Along Events Open.
 have [Front _]:=Signal start xs states u w x older rest Init Cut Log Live Fire Own EX.
 have [e [Member Id]]:=destination_lane _ _ NZ.
 have Control:=RFJointRecognized.controls _ _ _ _ _ _ _ _ Log Live (RFJointAlternate.ordinary _ _ _ _ Member Id Front).
 have Dest:=RFJointWBResolution.resolve _ _ _ _ _ _ _ _ _ Init Log Live Control.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [h [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst u w x. have Snap:=RFStorage.snapshot uv.
 have Reg:=RFJointDestinationISA.from_instruction Snap.
 unfold RFJointSignaturePort.register in Reg. rewrite Writer in Reg.
 have Select:selected e (lane_store uv)=Some (RFJointCSRForm.output k).
 { have S0:=RFJointSignatureWinner.winner Snap e Live.
   change (selected e (lane_store uv)=RFJointSignatureWinner.port (lane_store uv) (index e) (writer (lane_store uv))) in S0.
   rewrite S0 Writer /RFJointSignatureWinner.port Reg Id eqxx (RFJointISACatalog.control _ _ K). reflexivity. }
 have [_ Hit]:=RFJointWriteAtEX.actual v wv uv (index e) Live.
 rewrite (RFJointTicket.dispatched _ _ (RFJointTicket.nonzero e Member)) Dest -Id eqxx in Hit.
 have [_ [Unit Op]]:=RFJointSharedOwner.recovered _ _ _ _ _ _ _ _ _ _ _ e k Run Events Init Cut Log Member Select Fire.
 have Aligned:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ e k Run Init Cut Log Select Op.
 exists e. exact (conj Member (conj Id (conj Select (conj Hit (conj Unit Aligned))))).
Qed.
Section Head.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Fields:RFJointIRQWindow.narrowed choices inputs.
Hypothesis Prior:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (RFJointPrivilegeWindow.prior_request choices).
Hypothesis Before:short choices inputs.
Let Reads:=proj2 Fields.
Let Requests:=RFJointCounterStrict.restore_bases choices inputs result Run Along Front Routes (proj1 Fields) Prior Reads Before.
Let Regions:=RFJointIRQWindow.regions choices inputs result Run Along (proj1 Fields) Requests.
Let Commits:=RFJointCounterStrict.events choices inputs result Run Along Front Routes Regions Requests Reads Before.
Lemma owners_at start xs states u w x older row:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u ->writer u=Some row ->
 CSRPortModeTime.CSRPortModeTime.windows choices inputs CSRPortBranchHistory.CSRPortBranchHistory.source /\
 RFJointSharedOwner.owners choices inputs.
Proof.
 move=> Init Eq Log Live Writer.
 have [p [s1 [i [uv [Tail [U [Shape _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W [Q _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [r [prev [h [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have Ret:RFJointLastReturn.ret u=false.
 { case R0:(RFJointLastReturn.ret u);last reflexivity.
   subst u. have Code:=RFJointLastReturn.exact_word v wv uv Live R0.
   have Missing:=RFJointLastReturn.absent (RFStorage.snapshot uv) Code.
   rewrite Missing in Writer. discriminate Writer. }
 have Split:samples inputs=cat p [::i] by rewrite Eq Shape cats1.
 have NZ:p<>[::].
 { move=> F0. have Z:=f_equal (@size C.sample) F0. rewrite Q size_rcons in Z. discriminate Z. }
 have [tiny [ret [TinyRun [TinyAlong [TinySamples First]]]]]:=
    PCStrictCut.prefix choices inputs result p [::i] Run Along Split NZ.
 have Cut:samples inputs=cat (samples tiny) [::i] by rewrite TinySamples.
 have SmallFront:=RFJointPrivilegeWindow.front_cut _ _ _ _ Cut First Front.
 have SmallRoutes:=RFJointPrivilegeWindow.routes_cut _ _ _ _ _ Cut First Routes.
 have SmallRegions:=RFJointIRQStrictTickets.fields_cut _ _ _ _ Cut First Regions.
 have All:=PCStrictCut.windows choices inputs tiny [::i] _ Cut First Commits.
 have TinyCases:=cases_before choices tiny ret TinyRun TinyAlong SmallFront SmallRoutes SmallRegions
    (RFJointEventStall.strict _ _ All).
 have Tickets:=dispatch choices tiny ret TinyRun TinyAlong SmallFront SmallRoutes SmallRegions All
   (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ tiny _ Cut First Reads) (Before tiny i [::] Cut First).
 have Earlier:=PCStrict.history RFJointJumpBase.effects RFJointJumpBase.valid choices tiny ret TinyRun TinyAlong
    SmallFront TinyCases Tickets start p s1 _ (proj2 (First start) Init) Tail [::] ltac:(by rewrite cats0).
 have Cases:=cases_before choices inputs result Run Along Front Routes Regions (RFJointEventStall.strict _ _ Commits).
 have Paths:=RFJointReturnHistory.paths choices inputs result Run Along Front Cases
    start xs states u (w::x::older) [::] inputs Init ltac:(by rewrite cats0) Log Earlier Live Ret Eq (fun _=>iff_refl _).
 exact (conj Paths (RFJointEventStall.recover choices inputs result Run Along Commits Paths)).
Qed.
End Head.

Section All.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Fields0:RFJointSelectedSources.fields choices inputs.
Hypothesis Prior0:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (RFJointPageRetire.request choices).
Let Fields:=proj1 (RFJointSelectedSources.inputs_iff choices inputs) Fields0.
Let Prior:=proj2 (RFJointMemoryConsumers.previous choices inputs) Prior0.
Definition limited n:=
 forall start xs states u w x older rest row,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->size xs<=n ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 writer u=Some row -> RFJointCoverage.required (row_data row) u x older.
Lemma shorten n small rest:
 samples inputs=samples small++rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 size (samples small)<=n.+1 ->limited n ->short choices small.
Proof.
 move=> Cut First Length H tiny i tail Split Init start xs states u w x older more row Base Prefix Log Live Fire Own EX Writer.
 have Full:samples inputs=xs++(more++i::tail)++rest by rewrite Cut Split Prefix !catA.
 have Bound:size xs<=n.
 { rewrite Split Prefix !mathcomp.ssreflect.seq.size_cat /= in Length.
   change (is_true ((size xs).+1<=n.+1)).
   refine (leq_trans _ Length).
   rewrite addnS ltnS. exact (leq_trans (leq_addr (size more) (size xs)) (leq_addr (size tail) _)). }
 exact (H start xs states u w x older _ row (proj1 (First start) (proj1 (Init start) Base)) Full Bound Log Live Fire Own EX Writer).
Qed.
Lemma all_windows:winning choices inputs ->forall n,limited n.
Proof.
 move=> Win n. induction n as [|n IH].
 - move=> start xs states u w x older rest row Init Cut Length Log.
   have [p [s [i [v [_ [_ [Shape _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   rewrite Shape size_rcons in Length. discriminate Length.
 move=> start xs states u w x older rest row Init Cut Length Log Live Fire Own EX Writer NZ k K Legal c Adr.
 have Nonempty:xs<>[::].
 { have [p [s [i [v [_ [_ [Shape _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   move=> Empty. have E:=f_equal (@size C.sample) Shape. rewrite Empty size_rcons in E. discriminate E. }
 have [small [ret [SmallRun [SmallAlong [Eq First]]]]]:=
    PCStrictCut.prefix choices inputs result xs rest Run Along Cut Nonempty.
 have Split:samples inputs=cat (samples small) rest by rewrite Eq.
 have TinyFields:RFJointIRQWindow.narrowed choices small.
 { split.
   - exact (RFJointIRQWindow.memory_fields_cut _ _ _ _ Split First (proj1 Fields)).
   exact (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ small _ Split First (proj2 Fields)). }
 have Before:=shorten n small rest Split First ltac:(by rewrite Eq) IH.
 have SmallFirst:=proj2 (First start) Init.
 have [Paths Owners]:=owners_at choices small ret SmallRun SmallAlong
    (RFJointPrivilegeWindow.front_cut _ _ _ _ Split First Front)
    (RFJointPrivilegeWindow.routes_cut _ _ _ _ _ Split First Routes) TinyFields
    (PCStrictCut.windows choices inputs small rest _ Split First Prior) Before
    start xs states u w x older row SmallFirst Eq Log Live Writer.
 have Whole:samples small=xs++[::] by rewrite cats0.
 have [e [Member [Id [Select [Hit [Unit Aligned]]]]]]:=
    real choices small ret start xs states u w x older [::] row k
      SmallRun SmallAlong Paths Owners SmallFirst Whole Log Live Fire Own EX Writer NZ K.
 exact (proj2 (RFJointCounterReplay.window choices inputs start xs states u w x older c Init Log)
    (Win start xs states u w x older rest row k c e Init Cut Log Live Fire Own EX Writer NZ K Legal Adr
      Member Id Select Hit Unit Aligned)).
Qed.
Theorem restore:winning choices inputs ->RFJointCoverage.covers choices inputs RFJointCoverage.required.
Proof.
 move=> Win start xs states u w x older rest row Init Cut.
 exact (all_windows Win (size xs) start xs states u w x older rest row Init Cut (leqnn _)).
Qed.
Theorem exact_winners:RFJointCoverage.covers choices inputs RFJointCoverage.required <->winning choices inputs.
Proof. exact (conj (weaken _ _) restore). Qed.
Theorem joint:winning choices inputs ->
 (RFJointMemoryConsumers.targets choices inputs result <-> RFJointMemoryConsumers.remaining choices inputs result).
Proof.
 move=> Win. exact (RFJointMemoryConsumers.joint choices inputs result Run Along Front Routes Fields0 Prior0 (restore Win)).
Qed.
End All.
End RFJointCounterWinners.
Module RFJointCounterEnable.
Import CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples ActualFlatEdgeView ActualRegisterLane
 CSRPortPCPulse.CSRPortPCPulse ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition ids:seq (VarOrder.T*VarOrder.T):=[::
 (10087%num,10651%num);
 (10085%num,10648%num);
 (10083%num,10645%num);
 (10081%num,10642%num);
 (10079%num,10639%num);
 (10077%num,10636%num);
 (10075%num,10633%num);
 (10073%num,10630%num);
 (10071%num,10627%num);
 (10069%num,10624%num);
 (10067%num,10621%num);
 (10065%num,10618%num);
 (10063%num,10615%num);
 (10061%num,10612%num);
 (10059%num,10609%num);
 (10057%num,10606%num);
 (10055%num,10603%num);
 (10053%num,10600%num);
 (10051%num,10597%num);
 (10049%num,10594%num);
 (10047%num,10591%num);
 (10045%num,10588%num);
 (10043%num,10585%num);
 (10041%num,10582%num);
 (10039%num,10579%num);
 (10037%num,10576%num);
 (10035%num,10573%num);
 (10033%num,10570%num);
 (10031%num,10567%num);
 (10029%num,10564%num);
 (10027%num,10561%num)].
Definition pair e:=nth (0%num,0%num) ids (index e).-1.
Definition test g:=@Eprim_binop VarOrder.T Band
 (@Eprim_binop VarOrder.T Band
   (@Eprim_binop VarOrder.T Band (@Econst VarOrder.T (Fuint 1) [::true]) (@Eref VarOrder.T 9959%num))
    (@Eref VarOrder.T g)) (@Econst VarOrder.T (Fuint 1) [::true]).
Definition cast j:=@Ecast VarOrder.T AsUInt (@Eref VarOrder.T j).
Definition clear j:=@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T j) (@Econst VarOrder.T (Fuint 1) [::false]).
Definition checks e:=
 (S.lookup (pair e).1 S.table==Some true) &&
 (ForwardNodes.CSRRead.hit (pair e).2 (cast 9944%num) &&
  ForwardNodes.CSRRead.hit (pair e).1 (clear (pair e).2)).
Lemma valid:all checks lanes.
Proof. vm_compute. reflexivity. Qed.
Lemma shapes:map (fun e=>enable (target (path e))) lanes=map (fun e=>test (pair e).1) lanes.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module lanes.
Lemma typed (types:TE.env) g:
 TE.vtyp 9959%num types=Fuint 1 -> TE.vtyp g types=Fuint 1 ->
 L.type_of_fexpr (test g) types=Fuint 1.
Proof. move=> TV TR. cbn [test L.type_of_fexpr]. rewrite TV TR. reflexivity. Qed.
Lemma value_at (types:TE.env) g s:
 TE.vtyp 9959%num types=Fuint 1 ->TE.vtyp g types=Fuint 1 ->
 Store.acc 9959%num s=[::true] -> Store.acc g s=[::true] ->
 C.value (test g) s types=[::true].
Proof.
 move=> TV TR Go Gate.
 rewrite /test !value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 cbn [L.type_of_fexpr]. rewrite TV TR Go Gate. reflexivity.
Qed.
Lemma bits g s:
 S.lookup g S.table=Some true ->Store.acc 9959%num s=[::true] ->Store.acc g s=[::true] ->
 L.type_of_fexpr (test g) S.canonical=Fuint 1 /\ C.value (test g) s S.canonical=[::true].
Proof.
 move=> Mark Go Gate.
 have TV:TE.vtyp 9959%num S.canonical=Fuint 1:=CSRPortResetType.CSRPortResetType.commit_type.
 have TR:=S.predicate_type _ Mark.
 exact (conj (typed _ _ TV TR) (value_at _ _ _ TV TR Go Gate)).
Qed.
Local Transparent S.base.
Lemma checked {choices phase states st te} (snap:S.snapshot choices phase states st te) e:
 let s:=C.current_values st in
 List.In e lanes ->Store.acc 10444%num s=[::false] ->~~is_zero (Store.acc 9959%num s)=true ->
 enabled (target (path e)) choices phase st.
Proof.
 move=> s Member Cold Hit.
 have /andP[/eqP Mark /andP[Cast Body]]:=N.all_list_member _ _ _ _ valid Member.
 have [T V]:=ForwardNodes.CSRRead.read snap _ _ Cast Logic.eq_refl.
 unfold cast in T,V. cbn [L.type_of_fexpr] in T,V. rewrite (wire snap _ _ PCOriginal.clock_wire) in T V.
 change (TE.vtyp (pair e).2 te=Fuint 1) in T.
 change (Store.acc (pair e).2 s=C.fit (Fuint 1) (Store.acc 9944%num s)) in V.
 rewrite (path_value snap _ _ _ _ PCOriginal.clock_path) in Cold.
 have [_ Gate]:=ForwardNodes.CSRRead.read snap _ _ Body Logic.eq_refl.
 unfold clear in Gate. rewrite value_binary value_ref value_literal in Gate. cbn [L.type_of_fexpr] in Gate.
 unfold s in V,Cold. rewrite T V Cold in Gate.
 change (Store.acc (pair e).1 s=[::true]) in Gate.
 have [_ [word [_ Eq]]]:=S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_91716 ltac:(do 7 right;by left)).
 change (Store.acc 9959%num s=C.fit (L.type_of_fexpr
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 9943%num) (@Econst VarOrder.T (Fuint 1) [::true])) te) word) in Eq.
 cbn [L.type_of_fexpr] in Eq.
 rewrite (wire snap _ _ CSRPortCursorBase.CSRPortCursorBase.enable_wire) in Eq.
 change (Store.acc 9959%num s=C.fit (Fuint 1) word) in Eq.
 have [b B]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit word.
 rewrite B in Eq. rewrite Eq in Hit.
 have Go:Store.acc 9959%num s=[::true] by rewrite Eq;move:Hit;destruct b.
 have BodyEq:=RFJointCounterEdges.mapped _ _ _ _ _ shapes e Member.
 unfold enabled. rewrite BodyEq.
 apply (proj2 (P.invalid_free_expr_true_iff_legacy choices phase [::] (F.PropertyEnable (number (target (path e))))
   lo_module_0_ports lo_module_0_stmts (test (pair e).1) st Logic.eq_refl)).
 have Done:=bits (pair e).1 s Mark Go Gate.
 unfold S.canonical,S.base in Done. exact Done.
Qed.
Lemma current choices inputs result start u w past e:
 generated_lo_run choices inputs=Some result ->
 logged choices start (samples inputs) (C.final_state result) (u::w::past) ->
 List.In e lanes -> RFJointActive.valid u ->exists st,C.state_at [::] (C.final_state result)=Some st /\
 enabled (target (path e)) choices (R.observation_phase inputs) st.
Proof.
 move=> Run Log In Live.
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
 exists (view_state uv). exact (conj (S.root Snap) (checked Snap e In Cold Enable)).
Qed.
Local Transparent lanes.
Lemma lane choices inputs result e: RFIMC.nonzero_gprs choices inputs result ->List.In e lanes ->
 property (target (path e)) choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> G In.
 have All:List.Forall (fun e=>property (target (path e)) choices (R.observation_phase inputs) (C.final_state result)) lanes.
 { unfold RFIMC.nonzero_gprs in G.
   move:G=> [H31 [H30 [H29 [H28 [H27 [H26 [H25 [H24 [H23 [H22 [H21 [H20 [H19 [H18 [H17 [H16 [H15 [H14 [H13 [H12 [H11 [H10 [H9 [H8 [H7 [H6 [H5 [H4 [H3 [H2 H1]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].

   constructor;first exact H1.
   constructor;first exact H2.
   constructor;first exact H3.
   constructor;first exact H4.
   constructor;first exact H5.
   constructor;first exact H6.
   constructor;first exact H7.
   constructor;first exact H8.
   constructor;first exact H9.
   constructor;first exact H10.
   constructor;first exact H11.
   constructor;first exact H12.
   constructor;first exact H13.
   constructor;first exact H14.
   constructor;first exact H15.
   constructor;first exact H16.
   constructor;first exact H17.
   constructor;first exact H18.
   constructor;first exact H19.
   constructor;first exact H20.
   constructor;first exact H21.
   constructor;first exact H22.
   constructor;first exact H23.
   constructor;first exact H24.
   constructor;first exact H25.
   constructor;first exact H26.
   constructor;first exact H27.
   constructor;first exact H28.
   constructor;first exact H29.
   constructor;first exact H30.
   constructor;first exact H31.
   constructor. }
 exact (proj1 (List.Forall_forall _ _) All e In).
Qed.
End RFJointCounterEnable.

Module RFJointCounterPrefix.
Import CheckerRows.CheckerRows RFJointCounterWinners LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module lanes.
Definition observed choices inputs:=
 forall small ret rest,generated_lo_run choices small=Some ret ->
 lo_assumptions_along choices small ->samples inputs=cat (samples small) rest ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 RFIMC.nonzero_gprs choices small ret.
Theorem necessary choices inputs result:
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 observed choices inputs -> winning choices inputs.
Proof.
 move=> Run Along All start xs states u w x older rest row k c e Init Cut Log Live Fire Own EX Writer NZ K Legal Adr
   Member Id Select Hit Unit Aligned.
 have Nonempty:xs<>[::].
 { have [p [s [i [v [_ [_ [Shape _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   move=> Empty. have E:=f_equal (@size C.sample) Shape. rewrite Empty size_rcons in E. discriminate E. }
 have [small [ret [SmallRun [SmallAlong [Eq First]]]]]:=
    PCStrictCut.prefix choices inputs result xs rest Run Along Cut Nonempty.
 have Split:samples inputs=cat (samples small) rest by rewrite Eq.
 have Compare:=RFJointCounterEnable.lane choices small ret e (All _ _ _ SmallRun SmallAlong Split First) Member.
 have Base:=proj2 (First start) Init.
 have [actual [stores [Root [[initial [Started Recorded]] _]]]]:=RFObservation.generated_observation _ _ _ SmallRun.
 unfold ProtocolRun.initial_run in Base,Started.
 have Same:=Some_inj (Logic.eq_trans (Logic.eq_sym Base) Started). subst initial.
 have History:logged choices start (samples small) states (u::w::x::older) by rewrite Eq.
 have SameLog:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ History Recorded. subst stores.
 have [st [Here On]]:=RFJointCounterEnable.current choices small ret start u w _ e SmallRun Recorded Member Live.
 exact (proj1 (RFJointCounterReplay.observed choices small ret start u w x older e k c st
    SmallRun Base Recorded Here Member On Select Hit Own Unit Aligned Adr) Compare).
Qed.
Section Sufficiency.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Fields0:RFJointSelectedSources.fields choices inputs.
Hypothesis Prior0:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (RFJointPageRetire.request choices).
Theorem sufficient:winning choices inputs ->observed choices inputs.
Proof.
 move=> Win small ret rest TinyRun TinyAlong Cut First.
 have Full:=restore choices inputs result Run Along Front Routes Fields0 Prior0 Win.
 have Fields:=proj1 (RFJointSelectedSources.inputs_iff choices inputs) Fields0.
 have SmallFields:RFJointIRQWindow.narrowed choices small.
 { split.
   - exact (RFJointIRQWindow.memory_fields_cut _ _ _ _ Cut First (proj1 Fields)).
   exact (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ small _ Cut First (proj2 Fields)). }
 have Prior:=proj2 (RFJointMemoryConsumers.previous choices inputs) Prior0.
 have H:=RFJointIRQWindow.joint choices small ret TinyRun TinyAlong
    (RFJointPrivilegeWindow.front_cut _ _ _ _ Cut First Front)
    (RFJointPrivilegeWindow.routes_cut _ _ _ _ _ Cut First Routes) SmallFields
    (PCStrictCut.windows choices inputs small rest _ Cut First Prior)
    (RFPortJointBatch.RFJointStrictTickets.covers_cut _ _ _ _ _ Cut First Full).
 exact (proj1 (proj2 H)).
Qed.
Theorem exact_prefixes:winning choices inputs <->observed choices inputs.
Proof. exact (conj sufficient (necessary _ _ _ Run Along)). Qed.
End Sufficiency.
End RFJointCounterPrefix.

Definition counter_winners_audit :=
 (@RFJointCounterEnable.current,
  @RFJointCounterEnable.lane,
  @RFJointCounterPrefix.necessary,
  @RFJointCounterPrefix.sufficient,
  @RFJointCounterPrefix.exact_prefixes,
  @RFJointCounterReplay.window,
  @RFJointCounterReplay.exact_windows,
  @RFJointCounterReplay.observed,
  @RFJointCounterStrict.last_mode,
  @RFJointCounterStrict.events,
  @RFJointCounterStrict.restore_bases,
  @RFJointCounterWinners.weaken,
  @RFJointCounterWinners.real,
  @RFJointCounterWinners.owners_at,
  @RFJointCounterWinners.restore,
  @RFJointCounterWinners.exact_winners,
  @RFJointCounterWinners.joint).
Print Assumptions counter_winners_audit.
