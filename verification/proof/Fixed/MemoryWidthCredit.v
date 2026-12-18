From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerWiring
 TLBExecution ActualEdgeSnapshot RFPortObservation RFPortJointWindow RFPortJointPipeHistory
 RFPortJointPipeCone RFPortJointReady RFPortJointReadyCone RFPortJointQueueReset
 MemoryQueueRunHistory MemoryQueueControlBits MemoryQueueOccupancyCone MemoryQueueOccupancyStep MemoryQueueResetProtocol
 MemoryWidthCapture MemoryWidthHistory MemoryWidthQueue MemoryDataQueuePorts
 LoadReportPipelineMath LoadReportPipelineTrace.
Module MemoryWidthCredit.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointPipeHistory
 LoRunPrefixSamples.LoRunPrefixSamples LoadReportPipelineTrace.LoadReportPipelineTrace.
Local Notation full:=(MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full).
Local Notation push:=(MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.push).
Local Notation reset:=(MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.reset).
Local Notation take_in:=(RFJointPipeCone.captured).
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table R.eval_module.
Definition initial := Phase false false false.
Definition pulse read s := Event (high s (RFJointPipeCone.valid read)) (high s 80519%num)
   (high s 9943%num && high s 9942%num).
Definition consume read s := high s (RFJointReadyCone.request read).
Definition captured read s := high s (push read).
Definition start_empty read s := high s (MemoryWidthQueue.empty read).
Definition aligned read p s :=
 flush (pulse read s)=false -> (queued p || response (pulse read s))=true ->
 consume read s = retire p.
Fixpoint phases read (stores:seq Store.t) :=
 match stores with
 | [::]=>initial
 | x::past=>if size past==0 then initial else next (phases read past) (pulse read x)
 end.
Fixpoint history read (stores:seq Store.t) : Prop :=
 match stores with
 | [::]=>True
 | x::past=>if size past==0 then True else history read past /\
    permitted (phases read past) (pulse read x) /\ aligned read (phases read past) x
 end.
Lemma ignore x v r t f:
 (f=false -> (x || v)=true -> r=t) ->
 occupied x v (r || f)=occupied x v (t || f) /\
 take_in x v (r || f)=take_in x v (t || f).
Proof. destruct x,v,r,t,f;cbn;intuition discriminate. Qed.
Lemma advance read p s:
 onehot p -> permitted p (pulse read s) -> aligned read p s ->
 onehot (next p (pulse read s)) /\
 occupied (queued p) (response (pulse read s)) (RFJointReady.requested read s)=queued (next p (pulse read s)) /\
 take_in (queued p) (response (pulse read s)) (RFJointReady.requested read s)=response (pulse read s).
Proof.
 move=> One Permit Match.
 have [A B]:=ignore _ _ _ _ _ Match.
 have Release:RFJointReady.requested read s=consume read s || flush (pulse read s) by reflexivity.
 rewrite Release A B. split.
 - exact (LoadReportPipelineMath.LoadReportPipelineMath.next_onehot _ _ _ _ _ _ One Permit).
 split;first exact (LoadReportPipelineMath.LoadReportPipelineMath.tracks _ _ _ _ _ _ One Permit).
 case E:(response (pulse read s));last reflexivity.
 have Eq:=LoadReportPipelineMath.LoadReportPipelineMath.transfer (part p) (pend p) (retire p) (flush (pulse read s)) (response (pulse read s)) Permit E.
 change (queued p=retire p || flush (pulse read s)) in Eq.
 by rewrite -Eq;case:(queued p).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution) (start:C.circuit_state).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma edge read xs states s past rest :
 samples inputs=xs++rest -> RFObservation.logged choices start xs states (s::past) ->
 captured read s=take_in (high s (full read)) (response (pulse read s)) (RFJointReady.requested read s) /\
 exists root,C.state_at [::] states=Some root /\
 Store.acc (full read) (C.next_registers root)=
 [::if size past==0 then false else occupied (high s (full read)) (response (pulse read s)) (RFJointReady.requested read s)].
Proof.
 move=> Split Log.
 have [p [prev [i [v [Old [Eq [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst s. rewrite Shape -cats1 -catA in Split.
 have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Old.
 have [Push [_ Next]]:=RFJointPipeHistory.actual v read _ start p Init Trace.
 have Bit:=RFJointQueueReset.sample_bit _ _ _ p i rest Run Split.
 have Reset:=MemoryQueueResetProtocol.MemoryQueueResetProtocol.from_sample v read _ Eval Bit.
 have Take:=proj1 (RFJointReady.actual (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) read).
 have Use:high (lane_store v) (RFJointPipeCone.ready read)=RFJointReady.requested read (lane_store v).
 { by rewrite /high /lane_store Take single. }
 rewrite Use in Push Next. split.
 - by rewrite /captured /high Push single.
 exists (view_state v). split;first exact (view_root v).
 have Q:high (lane_store v) (reset read)=(size past==0).
 { by rewrite /high Reset single (RFJointQueueReset.count _ _ _ _ _ Old). }
 by rewrite Next Q.
Qed.
Lemma after read xs states stores:
 RFObservation.logged choices start xs states stores ->
 forall rest,samples inputs=xs++rest -> history read stores ->
 onehot (phases read stores) /\
 exists root,C.state_at [::] states=Some root /\
 Store.acc (full read) (C.next_registers root)=[::queued (phases read stores)].
Proof.
 move=> Log. induction Log as [|p prev past i final st Log IH Eval At]; move=>rest Split H.
 - have [root [Root [_ Next]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.initialized read _ _ _ Init.
   split;first reflexivity. exists root. exact (conj Root Next).
 have [_ [root [Root Next]]]:=edge read _ _ _ _ _ Split (RFObservation.append _ _ _ _ _ _ _ _ Log Eval At).
 cbn [history] in H. cbn [phases]. case Size:(size past==0) in H Next *.
 - split;first reflexivity. exists root. exact (conj Root Next).
 move:H=>[Past [Permit Align]]. rewrite -cats1 -catA in Split.
 have [One [old [Old Value]]]:=IH (i::rest) Split Past.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in At. have E:=Some_inj At. subst st.
 have Cur:high (lane_store v) (full read)=queued (phases read past).
 { by rewrite /high (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v read old Old) Value single. }
 have [Step [Track _]]:=advance read _ _ One Permit Align.
 split;first exact Step. exists root. split;first exact Root.
 change (Store.acc (full read) (C.next_registers root)=[::occupied (high (lane_store v) (full read))
   (response (pulse read (lane_store v))) (RFJointReady.requested read (lane_store v))]) in Next.
 by rewrite Cur Track in Next.
Qed.
Lemma empty_alias read:
 MemoryWidthQueue.empty read = MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.empty read.
Proof. by destruct read. Qed.
Theorem current read xs states s past rest:
 samples inputs=xs++rest -> RFObservation.logged choices start xs states (s::past) ->
 history read past ->
 high s (full read)=queued (phases read past) /\
 start_empty read s= ~~queued (phases read past).
Proof.
 move=> Split Log H.
 have [p [prev [i [v [Old [Eq [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst s. rewrite Shape -cats1 -catA in Split.
 have [_ [old [Root Value]]]:=after read _ _ _ Old _ Split H.
 have Full:Store.acc (full read) (lane_store v)=[::queued (phases read past)]
  by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v read old Root) Value.
 split;first by rewrite /high Full single.
 have [a [b Front]]:=MemoryQueueControlBits.MemoryQueueControlBits.frontier v read _ Full.
 have [_ Empty]:=MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.control_value
  choices _ [::] (view_types v) (lane_store v) read (queued (phases read past)) a b
  (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.empty read) (Fuint 1) [::~~queued (phases read past)]
  Front (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.equations v read) ltac:(by left).
 by rewrite /start_empty /high empty_alias Empty single.
Qed.
Theorem pushed read xs states s past rest:
 samples inputs=xs++rest -> RFObservation.logged choices start xs states (s::past) ->
 past<>[::] -> history read (s::past) -> captured read s=response (pulse read s).
Proof.
 move=> Split Log NE. cbn [history]. case H:(size past==0).
 - move/eqP:H=>Zero. destruct past;[contradiction|discriminate Zero].
 move=> [Past [Permit Align]].
 have [a [prev [i [v [Old [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Seq:samples inputs=a++i::rest by rewrite Split Eq -cats1 -catA.
 have [One _]:=after read _ _ _ Old _ Seq Past.
 have [Full _]:=current read _ _ _ _ _ Split Log Past.
 have [Push _]:=edge read _ _ _ _ _ Split Log.
 rewrite Push Full. exact (proj2 (proj2 (advance read _ _ One Permit Align))).
Qed.
End Run.
Print Assumptions current.
Print Assumptions pushed.
End MemoryWidthCredit.
