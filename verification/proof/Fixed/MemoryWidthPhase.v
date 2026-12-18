From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows
 RFPortJointBusyHistory RFPortJointBusyOrigin RFPortJointWindow RFPortObservation RFPortJointQueueReset
 ActualEdgeSnapshot RFPortJointPipeCone MemoryWidthCapture MemoryWidthSignal MemoryWidthHistory
 MemoryWidthCredit LoadReportPipelineMath LoadReportPipelineTrace.
(* Both queue directions share the physical recurrence used in RFJointPhysicalPhase.
   The pulse now comes directly from DUT report valid, separately on each port. *)
From NutFixed Require Import RFPortJointExitRun LSUResponseTransition LSUResponsePredecessor
 LSUResponseStateCone LSUWaitStable LSUResponseSilent LSUResponseRegister LSUReportPhaseEquation
 LSUReportPhaseGuards ActualEXNoDrainHistory MemoryQueueResetProtocol CacheLSUReset CheckerWiring.
Module MemoryWidthPhase.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples LoadReportPipelineTrace.LoadReportPipelineTrace MemoryWidthCredit.
Fixpoint obligations read (stores:seq Store.t):Prop:=
 match stores with
 | [::]=>True
 | s::past=>if size past==0 then True else obligations read past /\ aligned read (phases read past) s
 end.
Lemma response_now {choices ph prev i states}(v:edge_view choices ph prev i states) read:
 response (pulse read (lane_store v))=true ->
 is_zero (Store.acc 1808%num (lane_store v))=false.
Proof.
 move=> On. have H:MemoryWidthSignal.current read (lane_store v)=true.
 { case C0:(MemoryWidthSignal.current read (lane_store v));first reflexivity.
   have Z:=MemoryWidthCapture.absent v read C0.
   change (~~is_zero (Store.acc (RFJointPipeCone.valid read) (lane_store v))=true) in On.
   rewrite (path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ _ _ _ (MemoryWidthCapture.transfer read))
     (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Z) in On. discriminate On. }
 move/andP:H=>[Hit _]. exact (negbTE Hit).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition tracks (p:phase) (st:bits) :=
 (part p=true -> st=[::true;true]) /\ (pend p=true -> st<>[::false;true]).
Definition after p states :=
 forall root, C.state_at [::] states=Some root ->
 tracks p (Store.acc 80458%num (C.next_registers root)).
Lemma empty st:tracks initial st.
Proof. split;discriminate. Qed.
Lemma step p e st:
 (response e=true -> narrow e=true -> st=[::true;true]) ->
 (response e=true -> st<>[::false;true]) ->
 (part p=true -> st<>[::false;true]) ->
 tracks (next p e) st.
Proof.
 destruct p as [a b c],e as [r n f].
 unfold tracks,next,LoadReportPipelineMath.LoadReportPipelineMath.next_partial,
   LoadReportPipelineMath.LoadReportPipelineMath.next_pending.
 destruct f,r,n,a;simpl;intuition discriminate.
Qed.
Lemma authorize p e st:
 tracks p st -> (response e=true -> st=[::false;true]) ->
 (response e=true -> flush e=false) -> permitted p e.
Proof.
 move=> [Part Pending] Wait NoFlush. split.
 - move=> Active. have State:=Wait Active.
   split.
   + case A:(part p);last reflexivity. have X:=Part A. by rewrite State in X.
   + case A:(pend p);last reflexivity. exfalso. exact (Pending A State).
 - move=> Fired. case A:(response e);last reflexivity.
   have X:=NoFlush A. by rewrite Fired in X.
Qed.
Definition partial_birth read s (past:seq Store.t) :=
 (size past!=0) && ~~flush (pulse read s) && response (pulse read s) && narrow (pulse read s).
Lemma partial_at read s past:
 part (phases read (s::past))=partial_birth read s past.
Proof.
 cbn [phases]. unfold partial_birth. case:(size past==0);first reflexivity.
 change (LoadReportPipelineMath.LoadReportPipelineMath.next_partial
   (flush (pulse read s)) (response (pulse read s)) (narrow (pulse read s))=
   ((~~false && ~~flush (pulse read s)) && response (pulse read s) && narrow (pulse read s))).
 by case:(flush (pulse read s)).
Qed.
Lemma retiring read w d older:
 retire (phases read (w::d::older)) =
 ((size older!=0) && ~~flush (pulse read w) && ~~flush (pulse read d) &&
  (part (phases read older) || (response (pulse read d) && ~~narrow (pulse read d)))).
Proof.
 cbn [phases]. case:(size older==0).
 - change (LoadReportPipelineMath.LoadReportPipelineMath.next_retiring (flush (pulse read w)) false=false).
   by case:(flush (pulse read w)).
 change (LoadReportPipelineMath.LoadReportPipelineMath.next_retiring (flush (pulse read w))
   (LoadReportPipelineMath.LoadReportPipelineMath.next_pending (flush (pulse read d))
     (response (pulse read d)) (narrow (pulse read d)) (part (phases read older))) =
   ((~~false && ~~flush (pulse read w)) && ~~flush (pulse read d) &&
     (part (phases read older) || (response (pulse read d) && ~~narrow (pulse read d))))).
 by case:(flush (pulse read w));case:(flush (pulse read d)).
Qed.

Section Replay.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution)
 (start:C.circuit_state).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Exit:RFJointExitRun.rules choices start inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs start.
Variable read:bool.
Lemma reset_route (xs:seq C.sample) previous i states
 (v:edge_view choices (F.Cycle(size xs)) previous i states):
 Store.acc 80175%num (lane_store v)=Store.acc 10158%num (lane_store v).
Proof.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have A:=path_value Snap _ _ _ _ CacheLSUReset.CacheLSUReset.xbar_path.
 have B:=path_value Snap _ _ _ _ (MemoryQueueResetProtocol.MemoryQueueResetProtocol.route true).
 exact (Logic.eq_trans A (Logic.eq_sym B)).
Qed.
Lemma sample xs rest previous i states
 (v:edge_view choices (F.Cycle(size xs)) previous i states):
 samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs previous ->
 R.eval_module choices (F.Cycle(size xs)) 1 [::lo_module_0] 0%num [::] previous i false=Some states ->
 response (pulse read (lane_store v))=true ->
 Store.acc 80458%num (lane_store v)=[::false;true] /\
 Store.acc 80161%num (lane_store v)=[::true] /\
 is_zero (Store.acc 1808%num (lane_store v))=false.
Proof.
 move=> Split Trace Eval Active.
 have Live:=response_now v read Active.
 have State:=RFJointExitRun.response choices _ start Init inputs
   Exit xs rest _ _ _ v Split Trace Eval Live.
 split;first exact State. split;last exact Live.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Next]]]]]]]]]]] :=
   LSUResponseTransition.LSUResponseTransition.actual choices _ start xs _ _ _ _ v Init Trace.
 have Input:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value
   _ _ _ 80161%num (Fuint 1) [::valid] Front
   ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 2 right; left; reflexivity).
 destruct valid;first exact Input.
 have Bad:=LSUResponseSilent.LSUResponseSilent.response v Input. by rewrite Live in Bad.
Qed.
(* This invariant is deliberately one-sided. Pending only needs to exclude
   another state-2 response. Consecutive state-2 edges already imply no
   response, so completion, page-fault masks and the payload are irrelevant. *)
Lemma advance xs rest previous i states p
 (v:edge_view choices (F.Cycle(size xs)) previous i states):
 samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs previous ->
 R.eval_module choices (F.Cycle(size xs)) 1 [::lo_module_0] 0%num [::] previous i false=Some states ->
 Store.acc 80175%num (lane_store v)=[::false] -> tracks p (Store.acc 80458%num (lane_store v)) ->
 permitted p (pulse read (lane_store v)) /\ after (next p (pulse read (lane_store v))) states.
Proof.
 move=> Split Trace Eval Low Here. have Active:=sample xs rest _ _ _ v Split Trace Eval.
 split.
 - apply (authorize _ _ _ Here);first exact (fun H=>proj1 (Active H)).
   move=> H. have State:=proj1 (Active H).
   have Busy:RFJointBusyOrigin.pending (lane_store v).
   { unfold RFJointBusyOrigin.pending. rewrite State. discriminate. }
   have [Owner _]:=RFJointBusyHistory.seen choices inputs start Init Along Clear xs (i::rest) _ _ _ _ v Split Trace Busy.
   exact (ActualEXNoDrainHistory.ActualEXNoDrainHistory.observed choices _ start xs _ _ _ _ v Init Trace Owner).
 - move=> root Root. have Same:=Logic.eq_trans (Logic.eq_sym Root) (view_root v).
   injection Same as Eq. subst root. apply step.
   + move=> H Short. have [State [Valid _]]:=Active H.
     have Next:=LSUReportPhaseEquation.LSUReportPhaseEquation.partial_next choices _ start xs _ _ _ _ v Init Trace.
     have Ready:=LSUReportPhaseEquation.LSUReportPhaseEquation.ready v.
     change (~~is_zero (Store.acc 80519%num (lane_store v))=true) in Short.
     apply/eqP. rewrite Next Low State Valid Ready Short. reflexivity.
   + move=> H New. have [State [_ Sent]]:=Active H.
     have Bad:=LSUWaitStable.LSUWaitStable.no_response choices _ start xs _ _ _ _ v Init Trace State New.
     by rewrite Sent in Bad.
   + move=> Part. have P:LSUReportPhaseGuards.LSUReportPhaseGuards.partial (lane_store v)=true.
     { exact (introT eqP (proj1 Here Part)). }
     have Idle:=LSUReportPhaseGuards.LSUReportPhaseGuards.partial_clears choices _ start xs _ _ _ _ v Init Trace P.
     rewrite Idle. discriminate.
Qed.
Lemma chronological stores :
 forall xs states rest, samples inputs=xs++rest -> RFObservation.logged choices start xs states stores ->
 after (phases read stores) states /\ (obligations read stores -> history read stores).
Proof.
 elim:stores=>[|s past IH] xs states rest Seq Log.
 - split;first by move=> root _;exact (empty _). by [].
 - have [p [prev [i [v [Prior [Eq [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   cbn [phases obligations history]. case Warm:(size past==0).
   + split;first by move=> root _;exact (empty _). by [].
   + have Split:samples inputs=p++i::rest by rewrite Seq Shape -cats1 -catA.
     have [Mark Link]:=IH p prev (i::rest) Split Prior.
     have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Prior.
     have [old [Root _]]:=RFJointExitRun.history choices _ start Init inputs
       Exit p (i::rest) prev Split Trace.
     have Here:tracks (phases read past) (Store.acc 80458%num (lane_store v)).
     { rewrite (LSUResponseRegister.LSUResponseRegister.current_carry v _ Root). exact (Mark old Root). }
     have Bit:=RFJointQueueReset.reset _ _ _ _ _ _ _ _ _ Run Seq Log.
     rewrite Eq Warm in Bit.
     have Low:=Logic.eq_trans (reset_route _ _ _ _ v) Bit.
     have [Allow Step]:=advance p rest prev i states (phases read past) v Split Trace Eval Low Here.
     rewrite Eq. split;first exact Step.
     move=> [Prev Read]. exact (conj (Link Prev) (conj Allow Read)).
Qed.
Theorem witnessed stores xs states rest:
 samples inputs=xs++rest -> RFObservation.logged choices start xs states stores ->
 obligations read stores -> history read stores.
Proof. move=> Split Log. exact (proj2 (chronological stores xs states rest Split Log)). Qed.
Lemma wait xs states rest s past:
 samples inputs=xs++rest -> RFObservation.logged choices start xs states (s::past) ->
 response (pulse read s)=true -> RFJointBusyOrigin.pending s.
Proof.
 move=> Seq Log On.
 have [p [prev [i [v [Prior [Eq [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=p++i::rest by rewrite Seq Shape -cats1 -catA.
 subst s. have [State _]:=sample _ _ _ _ _ v Split (MemoryWidthHistory.execute _ _ _ _ _ Prior) Eval On.
 unfold RFJointBusyOrigin.pending. rewrite State. discriminate.
Qed.
Lemma partial_owner xs states rest x past:
 samples inputs=xs++rest -> RFObservation.logged choices start xs states (x::past) ->
 part (phases read past)=true -> RFJointBusyOrigin.pending x.
Proof.
 move=> Seq Log On.
 have [p [prev [i [v [Prior [Eq [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=p++i::rest by rewrite Seq Shape -cats1 -catA.
 have [Mark _]:=chronological past p prev (i::rest) Split Prior.
 have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Prior.
 have [old [Root _]]:=RFJointExitRun.history choices _ start Init inputs Exit p (i::rest) prev Split Trace.
 have Saved:=proj1 (Mark old Root) On.
 unfold RFJointBusyOrigin.pending. rewrite Eq (LSUResponseRegister.LSUResponseRegister.current_carry v _ Root) Saved.
 discriminate.
Qed.
Lemma prior s past:history read (s::past) -> history read past.
Proof. destruct past as [|x xs];first by []. exact (fun H=> proj1 H). Qed.
Lemma blocked w x past:
 history read (w::x::past) -> retire (phases read (w::x::past))=true ->
 response (pulse read w)=false.
Proof.
 move=> [_ [Allow _]].
 change (LoadReportPipelineMath.LoadReportPipelineMath.next_retiring (flush (pulse read w))
     (pend (phases read (x::past)))=true -> response (pulse read w)=false).
 case H:(response (pulse read w));last by [].
 have X:=proj2 ((proj1 Allow) H).
 by rewrite X;case:(flush (pulse read w)).
Qed.
Definition tracked read' u w x (past:seq Store.t):=
 start_empty read' u=false /\ captured read' w=false /\
 RFJointBusyOrigin.pending x /\
 (captured read' x=true \/
   match past with
   | [::]=>False
   | y::_=>captured read' y=true /\ RFJointBusyOrigin.pending y
   end).
Theorem past_transfer xs states rest u w x past:
 samples inputs=xs++rest -> RFObservation.logged choices start xs states (u::w::x::past) ->
 obligations read (w::x::past) -> retire (phases read (w::x::past))=true ->
 tracked read u w x past.
Proof.
 move=> Seq Log Obs Ret.
 have [p2 [s1 [c [uv [Tail [_ [Eq2 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [b [wv [Mid [_ [Eq1 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [p [prev [a [v [Old [_ [Eq0 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 have SeqW:samples inputs=p2++c::rest by rewrite Seq Eq2 -cats1 -catA.
 have SeqX:samples inputs=p1++b::c::rest by rewrite SeqW Eq1 -cats1 -catA.
 have SeqP:samples inputs=p++a::b::c::rest by rewrite SeqX Eq0 -cats1 -catA.
 have Hist:=witnessed _ _ _ _ SeqW Tail Obs.
 have X:=prior _ _ Hist.
 have [Full Empty]:=MemoryWidthCredit.current choices inputs result start Run Init read _ _ _ _ _ Seq Log Hist.
 split.
 - rewrite Empty. unfold queued,LoadReportPipelineMath.LoadReportPipelineMath.queued.
   by rewrite Ret orbT.
 split.
 - rewrite (MemoryWidthCredit.pushed choices inputs result start Run Init read _ _ _ _ _ SeqW Tail ltac:(discriminate) Hist).
   exact (blocked _ _ _ Hist Ret).
 rewrite retiring in Ret.
 have /andP[/andP[/andP[Length _] _] /orP[Previous|/andP[Now _]]]:=Ret.
 - split;first exact (partial_owner _ _ _ _ _ SeqX Mid Previous).
   right. destruct past as [|y older];first discriminate Previous.
   rewrite partial_at /partial_birth in Previous.
   have /andP[/andP[/andP[Len _] Pulse] _]:=Previous.
   have NE:older<>[::] by move=> Eq;rewrite Eq in Len;discriminate Len.
   split;last exact (wait _ _ _ _ _ SeqP Old Pulse).
   rewrite (MemoryWidthCredit.pushed choices inputs result start Run Init read _ _ _ _ _ SeqP Old NE (prior _ _ X)).
   exact Pulse.
 split;first exact (wait _ _ _ _ _ SeqX Mid Now).
 left. have NE:past<>[::] by move=> Eq;rewrite Eq in Length;discriminate Length.
 rewrite (MemoryWidthCredit.pushed choices inputs result start Run Init read _ _ _ _ _ SeqX Mid NE X).
 exact Now.
Qed.

End Replay.

Print Assumptions past_transfer.
End MemoryWidthPhase.
