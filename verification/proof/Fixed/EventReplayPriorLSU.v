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
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 RFPortObservation RFPortStorage RFPortJointWindow CSRPortPCFIFO CSRPortPCProtocol CSRPortPCXGate
 CSRPortData CSRPortIdleWiring CSRPortEventRequests CSRPortEventTrace CSRPortPCResolved77
 RFPortJointFlushLine RFPortJointBusyOrigin CSRPortIFUWalkBusy RFPortJointTokenPriorFault
 RFPortJointClockPins CSRPortIFUTrapData CSRPortIdleControl RFPortJointNoA RFPortJointAlignFault
 RFPortJointFaultProjection RFPortJointClockEX RFPortJointClockLSU RFPortJointClearHistory
 RFPortJointWalkFinal LSUIdleHistory LSUResponseStateBits LSUResponseOutput LSUResponseStateCone
 LSUResponsePredecessor LSUResponseTransition RFPortJointTokenHistory RFPortJointTokenTranslated
 RFPortJointWalkMark RFPortJointWalkClear RFPortJointExitProtocol RFPortJointWalkRegisters
 EventPortCommit MemoryPayloadPending.
Module EventReplayPriorLSU.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortEventRequests.CSRPortEventRequests
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Definition lsu x:=Store.acc 8367%num x==from_nat 3 1.
Lemma input {choices phase prev i final} (v:edge_view choices phase prev i final):
 let x:=lane_store v in active x 75994%num=true ->
 is_zero (Store.acc 8409%num x)=false /\ clear x=false.
Proof.
 move=> x Live. have Snap:=RFStorage.snapshot v.
 unfold x,lane_store in Live |- *.
 rewrite (CSRPortIdleWiring.CSRPortIdleWiring.n75994 Snap)
   (CSRPortIdleWiring.CSRPortIdleWiring.n75993 Snap)
   (CSRPortIdleWiring.CSRPortIdleWiring.n76497 Snap) in Live.
 have [Valid Keep]:=andP Live. split;first exact (negbTE Valid).
 have Flush:=proj1 (RFJointFlushLine.both Snap).
 have Quiet:=negbTE Keep.
 rewrite /active -Flush (CSRPortPCXGate.CSRPortPCXGate.flushed Snap) in Quiet.
 by case:(clear _) in Quiet |- *.
Qed.
Lemma delayed choices inputs start :
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 forall xs prev i final past rest (v:edge_view choices (F.Cycle (size xs)) prev i final),
 samples inputs=cat xs (i::rest) ->
 RFObservation.logged choices start xs prev past ->
 clear (lane_store v)=false ->
 is_zero (Store.acc 8409%num (lane_store v))=false ->
 Store.acc 80464%num (lane_store v)=[::false] \/ RFJointBusyOrigin.pending (lane_store v).
Proof.
 move=> Init Along xs prev i final past rest v Split Log Clear Live.
 destruct past as [|t past].
   - have [_ Eq]:=CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Log Logic.eq_refl.
     subst prev. left. exact (RFJointTokenPriorFault.initial choices _ _ _ _ _ v Init).
   have [prefix [before [j [u [Pre [_ [Eq Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
   have Full:samples inputs=cat prefix (j::i::rest) by rewrite Split Eq -cats1 -catA.
   have Earlier:=CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Pre.
   exact (CSRPortIFUWalkBusy.CSRPortIFUWalkBusy.delayed choices inputs start Init Along
     prefix _ _ _ _ _ _ _ u v Full Earlier Eval Live Clear).
Qed.
Definition late x:=(Store.acc 80458%num x==[::false;true]) || (Store.acc 80458%num x==[::true;true]).
(* Share the predecessor and token proof of LSUWaitingNoPageFault and
   LSUPartialNoPageFault. A state-1 predecessor can lead to state 2, but
   cannot lead directly to state 3. The common branch needs no PF premise. *)
Theorem no_page choices inputs start xs rest phase previous sample states
 (view:edge_view choices phase previous sample states) :
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 samples inputs=xs++rest -> ProtocolRun.execute choices start xs previous ->
 late (lane_store view)=true -> Store.acc 80464%num (lane_store view)=[::false].
Proof.
 move=> Init Along Split Trace Late.
 case/lastP:xs Trace Split=>[|prefix i] Trace Split.
 - change (Some start=Some previous) in Trace. injection Trace as Same. subst previous.
   exact (RFJointTokenPriorFault.initial choices _ start phase sample states view Init).
 have [before [Earlier Eval]]:=ProtocolRun.split_last choices start prefix i previous Trace.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 case Translation:(Store.acc 80458%num (lane_store v)==[::true;false]).
 - move/orP:Late=>[/eqP Wait|/eqP Partial].
   + exact (RFJointTokenTranslated.quiet choices _ start prefix _ _ _ _ _ _ _ v view Init Earlier
       (elimT eqP Translation) Wait).
   have Next:Store.acc 80458%num (C.next_registers (view_state v))=[::true;true].
   { rewrite -(LSUResponseRegister.LSUResponseRegister.current_carry view _ (view_root v)). exact Partial. }
   have [Wait _]:=LSUResponsePredecessor.LSUResponsePredecessor.actual choices _ start prefix _ _ _ _ v Init Earlier Next.
   by rewrite Wait in Translation.
 have Full:samples inputs=prefix++i::rest by rewrite Split -cats1 -catA.
 have Active:=RFJointExitProtocol.contract choices inputs start Init Along.
 have Reg:=RFJointWalkRegisters.actual choices inputs start Init.
 have [old [Root Prev]]:=RFJointTokenHistory.history choices _ start Init prefix before Earlier.
 have [a [b [A [B Linked]]]]:=RFJointTokenHistory.current choices _ _ _ _ v old Root Prev.
 destruct a.
 - destruct b.
   + have [LD ST]:=RFJointWalkClear.marked choices inputs start Init Along Active Reg prefix rest before i previous v Full Earlier A B.
     exact (RFJointTokenPriorFault.preserved v view LD ST).
   have Bad:=Linked Logic.eq_refl Logic.eq_refl. by rewrite Bad eqxx in Translation.
 case Quiet:(is_zero (Store.acc 5059%num (lane_store v))).
 - exact (RFJointTokenPriorFault.idle v view A Quiet).
 have Bad:=RFJointWalkMark.waiting choices inputs start Init Along Active prefix (i::rest) before _ _ _ v Full Earlier Quiet.
 by rewrite Bad eqxx in Translation.
Qed.
Lemma completed choices inputs start xs prev older i final rest
 (v:edge_view choices (F.Cycle (size xs)) prev i final) :
 let x:=lane_store v in
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs prev older ->
 lsu x=true -> is_zero (Store.acc 8856%num x)=false ->
 line x 4302%num=false -> line x 4300%num=false ->
 (line x 80463%num || line x 80462%num)=false -> late x=true.
Proof.
 move=> x Init Along Cut Log Unit Fire LP SP Align.
 have Trace:=CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Log.
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed _ _ _ _ _ _ _ _ v Init Along Cut Trace.
 have [_ [_ SC]]:=RFJointNoA.actual choices inputs start xs rest _ _ _ v Init Along Cut Trace.
 have SCo:is_zero (Store.acc 80211%num x)=true by unfold x;rewrite SC.
 have [LD ST]:=proj1 (Bool.orb_false_iff _ _) Align.
 have Quiet:(~~is_zero (Store.acc 76496%num x) || ~~is_zero (Store.acc 76024%num x) ||
       ~~is_zero (Store.acc 76021%num x))=false.
 { have Signals:=RFJointFaultProjection.signals (RFStorage.snapshot v).
   change (~~is_zero (Store.acc 76496%num x) || ~~is_zero (Store.acc 76024%num x) ||
       ~~is_zero (Store.acc 76021%num x)=
       (line x 4302%num || line x 4300%num || line x 80463%num || line x 80462%num)) in Signals.
   by rewrite Signals LP SP LD ST. }
 have [Pair D]:=proj1 (Bool.orb_false_iff _ _) Quiet.
 have [PF L]:=proj1 (Bool.orb_false_iff _ _) Pair.
 have Snap:=RFStorage.snapshot v.
 have [Page [Load StoreFault]]:=RFJointClockPins.faults Snap (negbFE PF) (negbFE L) (negbFE D).
 have UnitBit:Store.acc 8367%num x=from_nat 3 1:=elimT eqP Unit.
 have Result:=RFJointClockEX.lane Snap UnitBit Fire.
 have Normal:=RFJointClockLSU.normal Snap Idle SCo Page Load StoreFault Result.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front _]]]]]]]]]]]:=
    LSUResponseTransition.LSUResponseTransition.actual choices _ start xs _ _ _ _ v Init Trace.
 have Part:Store.acc 80519%num (lane_store v)=[::partial].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold LSUResponseStateCone.LSUResponseStateCone.frontier;cbn [List.In];tauto. }
 have Done:=LSUResponseOutput.LSUResponseOutput.normal choices _ start xs _ _ _ _ v
   partial Init Trace Page Load StoreFault Part Normal.
 unfold late,x. destruct partial.
 - by rewrite Done eqxx orbT.
 by rewrite (proj2 (proj2 Done)) eqxx.
Qed.
Definition page x:=line x 4302%num || line x 4300%num.
Definition mis x:=line x 80463%num || line x 80462%num.
Definition first x:=Store.acc 80458%num x==[::true;false].
Lemma classification x a b:Store.acc 80458%num x=[::a;b] ->
 first x=true \/ (Store.acc 80458%num x=zeros 2 \/ late x=true).
Proof.
 move=> Eq. rewrite /first /late Eq.
 destruct a,b;[right;right|left|right;right|right;left];reflexivity.
Qed.
Lemma silent {choices ph states state te} (snap:S.snapshot choices ph states state te):
 let x:=C.current_values state in Store.acc 80464%num x=[::false] ->page x=false.
Proof.
 move=> x PF. unfold x in PF |- *. rewrite (RFJointClockPins.page snap) in PF.
 have [L D]:=CSRPortIFUTrapData.CSRPortIFUTrapData.no_page snap PF.
 rewrite /active (path_value snap _ _ _ _ CSRPortIdleControl.CSRPortIdleControl.store) in L.
 rewrite /active (path_value snap _ _ _ _ CSRPortIdleControl.CSRPortIdleControl.load) in D.
 by rewrite /page /line L D.
Qed.
Lemma early x:first x=true -> late x=false /\ RFJointBusyOrigin.pending x.
Proof.
 move=> /eqP E. unfold late,RFJointBusyOrigin.pending. rewrite E. split;[reflexivity|discriminate].
Qed.
Section Current.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Variables (xs:seq C.sample) (i j k:C.sample) (tail:seq C.sample) (prev s0 s1 s2:C.circuit_state) (past:seq Store.t).
Context (v:edge_view choices (F.Cycle (size xs)) prev i s0)
 (w:edge_view choices (F.Cycle (size xs).+1) s0 j s1)
 (u:edge_view choices (F.Cycle (size xs).+2) s1 k s2).
Local Notation x:=(lane_store v).
Hypothesis Cut:samples inputs=cat xs (i::j::k::tail).
Hypothesis Old:RFObservation.logged choices start xs prev past.
Hypothesis Live:active (lane_store u) 11610%num=true.
Let Trace:=CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Old.
Lemma translating:first x=true ->page x=true /\ mis x=false.
Proof.
 move=> Yes. have [Early Busy]:=early _ Yes.
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed _ _ _ _ _ _ _ _ v Init Along Cut Trace.
 have [[_ Unit] [_ Aligned]]:=RFJointClearHistory.seen choices inputs start Init Along
   (RFJointWalkFinal.page choices inputs start Init Along) xs _ _ _ _ _ v Cut Trace Idle Busy.
 have Snap:=RFStorage.snapshot v.
 have [L D]:=proj2 (RFPortJointAlignFault.RFJointAlignFault.alignment Snap) Aligned.
 rewrite (path_value Snap _ _ _ _ RFJointClockPins.p80187) in L.
 rewrite (path_value Snap _ _ _ _ RFJointClockPins.p80186) in D.
 have Clean:mis x=false by rewrite /mis /line /lane_store L D.
 split;last exact Clean.
 case Q:(page x);first reflexivity.
 have [LP SP]:=proj1 (Bool.orb_false_iff _ _) Q.
 have LSU:lsu x=true by rewrite /lsu Unit eqxx.
 have Fire:=proj1 (EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live)).
 have Ended:=completed choices inputs start xs prev past i s0 _ v Init Along Cut Old LSU Fire LP SP Clean.
 by rewrite Ended in Early.
Qed.
Theorem owner:first x=page x /\ (page x=true ->mis x=false).
Proof.
 have [a [b State]]:=LSUResponseStateBits.LSUResponseStateBits.current choices _ start xs _ _ _ _ v Init Trace.
 case F:(first x).
 - have [Fault Aligned]:=translating F. exact (conj (Logic.eq_sym Fault) (fun _=>Aligned)).
 suff Off:page x=false by rewrite Off;split;[reflexivity|discriminate].
 case:(classification _ _ _ State)=>[Bad|[Cold|Late]];first by rewrite Bad in F.
 - have [_ On]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
   have Accept:active x 75994%num=true by rewrite /active On.
   have [Ready Clear]:=input v Accept.
   have [No|Busy]:=delayed choices inputs start Init Along xs prev i s0 past (j::k::tail) v Cut Old Clear Ready.
   + exact (silent (RFStorage.snapshot v) No).
   exact (False_rect _ (Busy Cold)).
 exact (silent (RFStorage.snapshot v) (no_page choices inputs start xs _ _ _ _ _ v Init Along Cut Trace Late)).
Qed.
Theorem actual:R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev i false=Some s0 ->
 (MemoryPayloadPending.open_request past <-> page x=true) /\ (page x=true ->mis x=false).
Proof.
 move=> EX. have Log:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have [Phase Clean]:=owner. split;last exact Clean.
 rewrite -(MemoryPayloadPending.opened past) -(MemoryPayloadPending.actual choices _ start Init _ _ _ _ Log).
 rewrite -Phase. exact (iff_refl _).
Qed.
End Current.
Print Assumptions owner.
Print Assumptions actual.
End EventReplayPriorLSU.
