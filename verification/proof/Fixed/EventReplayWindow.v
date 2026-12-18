From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutProof Require Import DecoderMaskProjection LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact CheckerSnapshot CheckerWiring CheckerRoutes RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow RFPortJointBits EventPortSources EventPortVector EventPortSignals MemoryEventActual CSRPortTrapPulse CSRPortPendingInputs CSRPortIFUIntrTypes CSRPortAsyncBits CSRPortEventPacked CSRPortEventPacket CSRPortEventTrace CSRPortEventBanks CSRPortEventIRQSlices CSRPortEventQueuePaths CSRPortEventQueueRead CSRPortDecoderFault CSRPortData ForwardNodes ActualEdgeSnapshot MemoryDataRequest CSRPortResetWarm RFPortJointActive EventPortCommit.
From NutFixed Require Import RFPortJointEventVisible EventPortGuard MemoryAssertion.
Module EventReplayWindow.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base R.eval_module.
Inductive item:=Instruction|Address|Cause.
Definition route f:=match f with
 |Instruction=>route_event_exceptionInst|Address=>route_event_exceptionPC|Cause=>route_event_cause end.
Definition test f:=target (route f).
Definition guard f:=match f with Instruction=>9947%num |Address=>9950%num |Cause=>9952%num end.
Definition fit:=C.fit (Fuint 64).
Definition difference:=Store.t->Store.t->Store.t->seq Store.t->bool.
Definition mismatch (miss:difference) stores:=match stores with
 |y::w::x::past=>miss y w x past
 |_=>false end.
Lemma routed f:List.In (route f) routes.
Proof. destruct f;[by left|right;by left|do 2 right;by left]. Qed.
Lemma exact_ports {choices ph states st te} (snap:S.snapshot choices ph states st te) f:
 property (test f) choices ph states <->
 (enabled (test f) choices ph st ->
 fit (Store.acc (left_source (route f)) (C.current_values st))=
 fit (Store.acc (right_source (route f)) (C.current_values st))).
Proof.
 have In:=routed f.
 have [L R]:=routed_operands snap _ (N.all_list_member _ _ _ _ all_routes_checked In).
 have Row:List.In (test f) rows by rewrite -all_targets /test;apply List.in_map.
 have W:width (test f) = 64 by destruct f.
 have Sizes:=CheckerRowsExact.CheckerRowsExact.property_iff snap _ Row
   ltac:(rewrite L fit_uint_low size_low;reflexivity) ltac:(rewrite R fit_uint_low size_low;reflexivity).
 rewrite /test in W. by rewrite Sizes /test L R W.
Qed.
Lemma agree (a b:bits):a=b <->(a!=b)=false.
Proof. split;first by move=> ->;rewrite eqxx.
 move=> E. case K:(a==b) in E;[exact (eqP K)|discriminate E].
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Variable f:item.
Variable miss:difference.
Definition failure:=exists st stores,C.state_at [::] final=Some st /\
 RFObservation.actual_log choices inputs result stores /\ enabled (test f) choices tick st /\
 mismatch miss stores=true.
Hypothesis source:forall initial pre prev i s0 j s1 k past
 (v:edge_view choices (F.Cycle (size pre)) prev i s0)
 (w:edge_view choices (F.Cycle (size (rcons pre i))) s0 j s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons pre i) j))) s1 k final),
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial pre prev past ->
 R.eval_module choices (F.Cycle (size pre)) 1 [::lo_module_0] 0%num [::] prev i false=Some s0 ->
 (fit (Store.acc (left_source (route f)) (lane_store u))=
  fit (Store.acc (right_source (route f)) (lane_store u)) <->
  miss (lane_store u) (lane_store w) (lane_store v) past=false).
Lemma reduce initial stores state te (snap:S.snapshot choices tick final state te):
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) final stores ->
 enabled (test f) choices tick state ->
 (property (test f) choices tick final <-> mismatch miss stores=false).
Proof.
 move=> Init Log On.
 case Small:(size stores<3).
 { have Quiet:=EventValidRoute.cold choices inputs result initial stores state te Init Log snap Small.
   have [_ [_ D]]:=MemoryEventActual.MemoryEventActual.history choices _ initial Init _ _ _ Log state (S.root snap).
   have R0:=EventPortSignals.EventPortSignals.valid snap.
   change (Store.acc 13846%num (C.current_values state)=[::EventValidRoute.report (C.current_values state)]) in R0.
   rewrite Quiet in R0.
   have Off:MemoryEventActual.MemoryEventActual.delivered stores=false.
   { destruct stores as [|y [|w [|x past]]];try reflexivity;last discriminate Small.
     exact (andbF _). }
   rewrite Off in D. exfalso.
   exact (EventPortGuard.EventPortGuard.disabled _ _ _ (test f) (guard f)
     ltac:(by destruct f) (EventPortGuard.EventPortGuard.off snap D R0) On). }
 destruct stores as [|y [|z [|x past]]];try discriminate Small.
 have [p2 [s1 [k [uv [Tail [U [Full Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [j [wv [LogX [W [S1 Mid]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [pre [prev [i [v [Old [X [S0 EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ LogX.
 subst y z x p2 p1.
 have Last:=view_root uv. rewrite (S.root snap) in Last. have Eq:=Some_inj Last. subst state.
 have E:=source initial pre prev i s0 j s1 k past v wv uv Init Old EX.
 rewrite (exact_ports snap f). split.
 - move=> H. exact (proj1 E (H On)).
 move=> Hit _. exact (proj2 E Hit).
Qed.
Theorem exact_failure:property (test f) choices tick final <-> ~failure.
Proof.
 have [state [te Snap]]:=S.observed _ _ _ Run. split.
 - move=> H [st [stores [Root [[initial [Init Log]] [On Diff]]]]].
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
   have E:=proj1 (reduce _ _ _ _ Snap Init Log On) H. by rewrite E in Diff.
 move=> No. apply (proj2 (exact_ports Snap f)). move=> On.
 have [st [stores [Root [[initial [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 have E:mismatch miss stores=false.
 { case D:(mismatch miss stores);last reflexivity. exfalso. apply No. exists state,stores.
   exact (conj (S.root Snap) (conj (ex_intro _ initial (conj Init Log)) (conj On D))). }
 exact (proj1 (exact_ports Snap f) (proj2 (reduce _ _ _ _ Snap Init Log On) E) On).
Qed.
End Run.
Print Assumptions exact_failure.
End EventReplayWindow.
