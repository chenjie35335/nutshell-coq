From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts ValueFlowCertificates LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerWiring
 ActualEdgeSnapshot ForwardNodes LSUResponseRegister RFPortJointNoAGates RFPortJointReadCommand
 RFPortJointTokenFirst RFPortJointBusyOrigin RFPortJointBusyHistory RFPortObservation
 MemoryWidthReference MemoryWidthLaunch MemoryWidthHistory MemoryWidthQueue MemoryDataQueuePorts MemoryWidthSignal RFPortJointWindow MemoryWidthSame MemoryWidthOwner.
Module MemoryWidthHold.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples RFJointNoAGates RFJointReadCommand
 ForwardNodes.ForwardNodes RFJointBusyOrigin MemoryWidthInterval MemoryWidthOwner.
Definition command bit:=[::bit;false;false;false].
Definition seeded bit:=[::(99%num,(Fuint 4,command bit));(105%num,(Fuint 1,[::true]))].
Lemma classified bit:
 let table:=V.run_value_flow (seeded bit) selected in
 V.check_value_target 1835%num [::~~bit] table && V.check_value_target 1852%num [::bit] table.
Proof. destruct bit;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table dictionary R.eval_module.
Lemma padded b:
 C.fit (Fuint 4) (LoFirrtl.eunop_op (Upad 4) (Fuint 1) [::b])=command b.
Proof. by destruct b. Qed.
Lemma successful {choices ph ss st te} (snap:S.snapshot choices ph ss st te):
 let s:=C.current_values st in Store.acc 80196%num s=[::true] ->
 MemoryWidthLaunch.sent s=true.
Proof.
 move=> s V0.
 have [B Y]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80467)) Logic.eq_refl.
 rewrite T.value_mux T.value_ref !T.value_literal in Y.
 have Tag:TE.vtyp 80467%num te=Fuint 1 by exact B.
 have [b Bit]:exists b,Store.acc 80467%num s=[::b].
 { unfold s. rewrite Y. exists (~~is_zero (Store.acc 80510%num (C.current_values st))).
   by case:(is_zero (Store.acc 80510%num (C.current_values st))). }
 have [z [E Save]]:=S.connections snap _ _ (connection_pending _ _ (member lo_module_0_stmt_18219 ltac:(by left)) outside).
 change (Some (LoFirrtl.eunop_op (Upad 4) (TE.vtyp 80467%num te) (Store.acc 80467%num s))=Some z) in E.
 rewrite Tag Bit in E.
 have Cmd:Store.acc 80193%num s=command b.
 { unfold s. rewrite Save (wire snap _ _ t80193) -(Some_inj E). exact (padded b). }
 have Facts:V.frontier_facts te s (seeded b).
 { constructor;first by split;[exact (wire snap _ _ t99)|unfold s in Cmd |- *;rewrite (path_value snap _ _ _ _ p99) Cmd;destruct b].
   constructor;first by split;[exact (wire snap _ _ t105)|unfold s in V0 |- *;rewrite (path_value snap _ _ _ _ p105) V0].
   constructor. }
 have /andP[A D]:=classified b. have Eq:=equations snap _ checked.
 have Read:=V.checked_value_target_sound _ _ _ _ choices ph [::] te s Facts Eq A.
 have Write:=V.checked_value_target_sound _ _ _ _ choices ph [::] te s Facts Eq D.
 rewrite /MemoryWidthLaunch.sent Read Write. by destruct b.
Qed.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs start.
Theorem pending_source xs st past:
 RFObservation.logged choices start xs st past ->
 forall rest,samples inputs=xs++rest ->
 forall ph i after (u:edge_view choices ph st i after), pending (lane_store u) ->
 exists q,newest past=Some q /\ resident (lane_store u) past q.
Proof.
 move=> Log.
 induction Log as [|p prev older a final root Log IH Eval At];move=> rest Split ph i after u Busy.
 - have [old [Root [_ Zero]]]:=LSUResponseRegister.LSUResponseRegister.initialized choices _ _ Init.
   exfalso. apply Busy. by rewrite (LSUResponseRegister.LSUResponseRegister.current_carry u old Root) Zero.
 rewrite -cats1 -catA in Split. change (samples inputs=p++a::rest) in Split.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in At. have Same:=Some_inj At. subst root.
 have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Log.
 have [Hold _]:=RFJointBusyHistory.held choices inputs start Init Along Clear p rest _ _ _ v _ _ _ u Split Trace Eval Busy.
 change (exists q,newest (lane_store v::older)=Some q /\ resident (lane_store u) (lane_store v::older) q).
 have Quiet:is_zero (Store.acc 8924%num (lane_store v))=true by rewrite Hold.
 change (exists q,(if MemoryWidthLaunch.sent (lane_store v) then Some (lane_store v) else newest older)=Some q /\
    resident (lane_store u) (lane_store v::older) q).
 case Sent:(MemoryWidthLaunch.sent (lane_store v)).
 - exists (lane_store v). split;first reflexivity. exact (stalled _ _ _ _ Quiet (now _ _)).
 have Before:pending (lane_store v).
 { move=> Idle. have Next:pending (C.next_registers (view_state v)).
   { unfold pending in Busy. by rewrite (LSUResponseRegister.LSUResponseRegister.current_carry u _ (view_root v)) in Busy. }
   have [_ [Issued _]]:=RFJointTokenFirst.capture choices _ start p _ _ _ _ v Init Trace Idle Next.
   have Fired:=successful (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) Issued.
   change (MemoryWidthLaunch.sent (lane_store v)=true) in Fired. rewrite Fired in Sent. discriminate Sent. }
 have [q [Owner Resident]]:=IH _ Split _ _ _ v Before.
 exists q. exact (conj Owner (stalled _ _ _ _ Quiet Resident)).
Qed.
Definition capture read x:=ForwardNodes.CSRRead.enabled x (MemoryDataQueuePorts.MemoryDataQueuePorts.fire (MemoryWidthQueue.port read)).
Definition schedule read u w x past:=
 ForwardNodes.CSRRead.enabled u (MemoryWidthQueue.empty read)=false /\
 capture read w=false /\
 (if capture read x then MemoryWidthSignal.current read x=true
  else match past with
  | [::]=>False
  | y::_=>capture read y=true /\ MemoryWidthSignal.current read y=true /\ pending y
  end).
Lemma resident_request read xs states u w x past rest :
 RFObservation.logged choices start xs states (u::w::x::past) ->
 samples inputs=xs++rest ->
 pending x ->
 schedule read u w x past ->
 exists q,owner read (u::w::x::past)=Some q /\ resident x past q.
Proof.
 move=> Log Split Busy [Full [Safe Timing]].
 have [p2 [s1 [c [uv [Tail [U [Eq2 C2]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [b [wv [Mid [W [Eq1 C1]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [p [prev [a [v [Old [X [Eq0 C0]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 subst xs p2 p1 x.
 have Seq:samples inputs=p++a::b::c::rest by rewrite Split -!cats1 -!catA.
 unfold capture in Safe,Timing. cbn [owner buffered]. rewrite Full Safe.
 case Take:(ForwardNodes.CSRRead.enabled (lane_store v)
   (MemoryDataQueuePorts.MemoryDataQueuePorts.fire (MemoryWidthQueue.port read))) in Timing *.
 - unfold response. rewrite Timing. exact (pending_source _ _ _ Old _ Seq _ _ _ v Busy).
 destruct past as [|y prior];first contradiction.
 move:Timing=>[Fired [Accepted Before]].
 cbn [buffered]. rewrite Fired /response Accepted.
 have [r [s [i [edge [Log0 [Y [Eq E]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Old.
 subst p y. rewrite -cats1 -catA in Seq.
 change (samples inputs=r++i::a::b::c::rest) in Seq.
 have [q [First Keep]]:=pending_source _ _ _ Log0 _ Seq _ _ _ edge Before.
 have [Hold _]:=RFJointBusyHistory.held choices inputs start Init Along Clear r _ _ _ _ edge _ _ _ v
    Seq (MemoryWidthHistory.execute _ _ _ _ _ Log0) E Busy.
 exists q. split;first exact First.
 exact (stalled (lane_store v) (lane_store edge) prior q ltac:(by rewrite Hold) Keep).
Qed.
End Prefix.


Definition timing choices inputs result read :=
 forall start st u w x past,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) (u::w::x::past) ->
 C.state_at [::] (C.final_state result)=Some st ->
 enabled (MemoryWidthReference.check read) choices (R.observation_phase inputs) st ->
 pending x /\ schedule read u w x past.
Theorem deliver choices inputs result read:
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 (forall start,ProtocolRun.initial_run choices inputs start ->
    RFJointBusyHistory.no_abort choices inputs start) ->
 timing choices inputs result read ->
 property (MemoryWidthReference.check read) choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Along Clear Time.
 apply (MemoryWidthOwner.in_order choices inputs Along result Run read).
 move=> start st u w x past Init Log Root Checked.
 have [Busy Rec]:=Time _ _ _ _ _ _ Init Log Root Checked.
 exact (resident_request choices inputs start Init Along (Clear _ Init) read _ _ _ _ _ _ [::]
    Log ltac:(by rewrite cats0) Busy Rec).
Qed.
Print Assumptions deliver.
End MemoryWidthHold.

From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ActualEdgeSnapshot
 TLBExecution RFPortObservation RFPortJointWindow RFPortJointClockPins RFPortJointClockEX RFPortJointClockLSU
 RFPortJointNoA RFPortJointFaultBlock RFPortJointBusyOrigin MemoryWidthHistory MemoryWidthReference
 LSUIdleHistory LSUResponseOutput LSUResponseFire LSUResponseHistory LSUResponsePredecessor
 LSUResponseTransition LSUResponseStateCone MemoryLaneReference EventPortCommit MemoryLaneReports ForwardNodes RFPortJointQueueReset.
Module MemoryWidthArrival.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointBusyOrigin
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table R.eval_module.
Definition ready s:= Store.acc 80458%num s=[::false;true] /\ Store.acc 1808%num s=[::true].
Definition arrived x (past:seq Store.t):=
 ready x \/ (Store.acc 80458%num x=[::true;true] /\
    match past with y::_=>ready y|[::]=>False end).
Lemma active x:ready x -> pending x.
Proof. move=> [E _]. unfold pending. rewrite E. discriminate. Qed.
Lemma outstanding x past:arrived x past -> pending x.
Proof. move=> [Now|[Late _]];first exact (active _ Now). unfold pending. rewrite Late. discriminate. Qed.
Lemma clear {choices phase states st te} (snap:S.snapshot choices phase states st te) read:
 enabled (MemoryWidthReference.check read) choices phase st ->
 is_zero (Store.acc 11610%num (C.current_values st))=false /\
 RFJointFaultBlock.memory (C.current_values st)=false.
Proof.
 move=> On.
 have [Live OK]:=MemoryLaneReference.access snap read (number (MemoryWidthReference.check read))
    (MemoryWidthReference.reset read) ltac:(destruct read;exact On).
 have [a [A [Hit Permit]]]:=MemoryLaneReference.witness _ _ OK.
 have [LM LP]:=MemoryLaneReference.no_fault snap read _ A Hit Permit true.
 have [SM SP]:=MemoryLaneReference.no_fault snap read _ A Hit Permit false.
 split;first exact (negbTE Live).
 change ((ForwardNodes.CSRRead.enabled (C.current_values st) (MemoryLaneReports.page_node true) ||
          ForwardNodes.CSRRead.enabled (C.current_values st) (MemoryLaneReports.page_node false) ||
          ForwardNodes.CSRRead.enabled (C.current_values st) (MemoryLaneReports.mis_node true) ||
          ForwardNodes.CSRRead.enabled (C.current_values st) (MemoryLaneReports.mis_node false))=false).
 by rewrite LP SP LM SM.
Qed.
Lemma split3 a b c:(~~ a || ~~ b || ~~ c)=false -> a=true /\ b=true /\ c=true.
Proof. by destruct a,b,c;move=> E;try discriminate E;repeat split. Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Theorem window xs states u w x past rest:
 RFObservation.logged choices start xs states (u::w::x::past) ->
 samples inputs=xs++rest ->
 Store.acc 8367%num x=from_nat 3 1 ->
 RFJointFaultBlock.consistent x u ->
 is_zero (Store.acc 11610%num u)=false ->
 RFJointFaultBlock.memory u=false ->
 arrived x past.
Proof.
 move=> Log Split Unit Good Live Clean.
 have [p2 [s1 [c [uv [Tail [U [Eq2 C2]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [b [wv [Mid [W [Eq1 C1]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [p [prev [a [v [Old [X [Eq0 C0]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 subst xs p2 p1 x u.
 have Seq:samples inputs=p++a::b::c::rest by rewrite Split -!cats1 -!catA.
 have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Old.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start p _ _ _ _ v Init Along Seq Trace.
 have [_ [_ Low]]:=RFJointNoA.actual choices inputs start p _ _ _ _ v Init Along Seq Trace.
 have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v wv uv Live.
 have [PF [LD ST]]:=split3 _ _ _ (eq_trans (RFJointFaultBlock.projected Snap _ Good) Clean).
 have [Page [Load StoreFault]]:=RFJointClockPins.faults Snap PF LD ST.
 have Out:=RFJointClockEX.lane Snap Unit Fire.
 have Normal:=RFJointClockLSU.normal Snap Idle ltac:(by rewrite Low) Page Load StoreFault Out.
 have [finish [enable [valid [reqready [resp [reqvalid [pf [part [i [j [Front Next]]]]]]]]]]]:=
 LSUResponseTransition.LSUResponseTransition.actual choices _ start p _ _ _ _ v Init Trace.
 have Part:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80519%num(Fuint 1)[::part] Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 7 right; by left).
 have State:=LSUResponseOutput.LSUResponseOutput.normal choices _ start p _ _ _ _ v part Init Trace Page Load StoreFault Part Normal.
 destruct part;last first.
 - have [Valid [Ready Busy]]:=State. left. exact (conj Busy (LSUResponseFire.LSUResponseFire.response v Valid Ready)).
 right. split;first exact State.
 have [prefix [input [before [prior [Shape [_ [Eval [Wait [Valid [Ready Kind]]]]]]]]]]:=
 LSUResponseHistory.LSUResponseHistory.narrow choices _ start p _ _ _ _ v Init Trace State.
 destruct past as [|y earlier].
 - have Len:size p = 0 by exact (RFJointQueueReset.count _ _ _ _ _ Old).
   rewrite Shape size_rcons in Len. discriminate Len.
 have [r [s [k [edge [Log0 [Y [Eq E]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Old.
 have Same:=view_root prior. rewrite (view_root edge) in Same.
 have Pair:ready (lane_store prior):=conj Wait (LSUResponseFire.LSUResponseFire.response prior Valid Ready).
 rewrite Y. unfold lane_store in Pair |- *. rewrite (Some_inj Same). exact Pair.
Qed.
End Run.


End MemoryWidthArrival.
From NutFixed Require Import MemoryWidthCapture.
Module MemoryWidthCombine.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples MemoryWidthHold MemoryWidthArrival.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table R.eval_module.
Lemma owner_flag read choices init start xs final s past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (s::past) ->
 capture read s=true -> MemoryWidthSignal.current read s=true.
Proof.
 move=> Init Log.
 have [p [prev [i [v [Before [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite Eq. exact (MemoryWidthCapture.accepted v read init start p Init (MemoryWidthHistory.execute _ _ _ _ _ Before)).
Qed.
Definition routed read u w x (past:seq Store.t):=
 ForwardNodes.CSRRead.enabled u (MemoryWidthQueue.empty read)=false /\
 capture read w=false /\
 (ready x -> capture read x=true) /\
 (Store.acc 80458%num x=[::true;true] ->
  match past with y::_=>capture read y=true|[::]=>False end).
Lemma present read choices init start xs states u w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states (u::w::x::past) ->
 arrived x past -> routed read u w x past -> schedule read u w x past.
Proof.
 move=> Init Log Time [Full [Safe [Now Prior]]].
 have [p2 [s1 [c [uv [Tail _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [b [wv [Mid _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 split;first exact Full. split;first exact Safe.
 case E:(capture read x);first exact (owner_flag read _ _ _ _ _ _ _ Init Mid E).
 move:Time=>[Here|[Late Before]].
 - have D:=Now Here. rewrite E in D. discriminate D.
 have Took:=Prior Late. destruct past as [|y older];first contradiction.
 have [p [prev [a [v [Old _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 exact (conj Took (conj (owner_flag read _ _ _ _ _ _ _ Init Old Took)
   (MemoryWidthArrival.active y Before))).
Qed.
Definition ticket read choices inputs result:=
 forall start st u w x past,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) (u::w::x::past) ->
 C.state_at [::] (C.final_state result)=Some st ->
 enabled (MemoryWidthReference.check read) choices (R.observation_phase inputs) st ->
 Store.acc 8367%num x=from_nat 3 1 /\ RFJointFaultBlock.consistent x u /\ routed read u w x past.
Theorem original read choices inputs result:
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 (forall start,ProtocolRun.initial_run choices inputs start ->
    RFJointBusyHistory.no_abort choices inputs start) ->
 ticket read choices inputs result ->
 property (MemoryWidthReference.check read) choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Along AbortFree Events.
 apply (deliver _ _ _ _ Run Along AbortFree).
 move=> start st u w x past Init Log Root On.
 have [Unit [Fault Route]]:=Events _ _ _ _ _ _ Init Log Root On.
 have [state [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst st.
 have [Live Clean]:=MemoryWidthArrival.clear Snap _ On.
 have [p [prev [i [v [Before [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Same:=view_root v. rewrite (S.root Snap) in Same.
 have State:u=C.current_values state by rewrite Eq /lane_store -(Some_inj Same).
 rewrite -State in Live Clean.
 have Arr:=MemoryWidthArrival.window choices inputs start Init Along _ _ _ _ _ _ [::] Log
   ltac:(by rewrite cats0) Unit Fault Live Clean.
 exact (conj (outstanding _ _ Arr) (present read _ _ _ _ _ _ _ _ _ Init Log Arr Route)).
Qed.
Print Assumptions original.
End MemoryWidthCombine.
