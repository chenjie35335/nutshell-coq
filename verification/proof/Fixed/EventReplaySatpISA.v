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
From NutFixed Require Import RFPortStorage CSRPortDecode CSRPortCauseInput EventPortVector EventPortReferenceVector.
From NutFixed Require Import CSRPortTrapEdges CSRPortTrapSources CSRPortTrap CSRPortTrapLogic
 CSRPortTrapMux CSRPortALU RegisterEdge CSRPortPCResolved77 CSRPortResetFacts.
From NutProof Require Import LoExpressionFacts.

From NutFixed Require Import RFPortJointTrapVisible CSRPortTrapPulse MemoryDataRequest EventPortSources.
From NutFixed Require Import EventReplayLastCause EventInterruptCone.
From NutFixed Require Import EventReplayCauseWords EventReplayCauseSoftware CSRPortThreeView
 CSRPortWritePolicy CSRPortIRQRoute CSRPortIssueEnable CSRPortPlainMatch
 CSRPortEventTrace CSRPortEventPacked CSRPortArithmetic CSRPortOpcode.
From NutFixed Require Import RFPortProduct EventPortCommit CSRPortModeTime CSRPortMisaHistory CSRPortMisaStep CSRPortIRQPorts CSRPortTrapDestination CSRPortTrapXL CSRPortPlainAccess FixedCSRXLen FixedCSRGuards EventReplayIssue CSRPortEventRequests.
From NutFixed Require Import CommitPCContract CSRPortTrapPC ReferenceEventPC EventReplayCauseISA
 CSRPortPhysical FixedCSRReadResult FixedCSRReadPorts FixedCSRPrefixWires CSRPortUniform
 CSRPortPlainRead CSRPortOldBank FixedCSRPresence.
From NutFixed Require RFPortCSRBinding ForwardNodes.
From NutFixed Require Import EventReplaySavedPC RFPortJointSatpVisible CSRPortIRQPolicy CSRPortIRQIntent.
From NutFixed Require LatestVisibleWrite.
Module EventReplaySatpISA.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode
 CSRPortIRQPolicy.CSRPortIRQPolicy CSRPortIRQIntent.CSRPortIRQInstructions RFJointSatpLedger.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation port:=CSRPortUniform.CSRPortUniform.USatp.
Local Notation rv64:=FixedCSRXLen.FixedCSRXLen.rv64.
Local Notation strobe:=CSRPortIRQRoute.CSRPortIRQRoute.strobe.
Local Notation reset:=CSRPortWindow.CSRPortWindow.reset.
Definition issue x:=if reset x then Some (zeros 64) else
 if strobe x 9 384 then Some (CSRPortALU.CSRPortALU.data (EventReplayUniformWrite.rmw port x)) else None.
Lemma actual {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let x:=C.current_values state in issue x=dport x.
Proof.
 move=> x. rewrite /issue /dport /satp_issue. case:(reset x);first reflexivity.
 change ((if strobe x 9 384 then Some (CSRPortALU.CSRPortALU.data (EventReplayUniformWrite.rmw port x)) else None)=
 option_map datum (if strobe x 9 384 then Some (Access Satp (CSRPortALU.CSRPortALU.ex_request x)) else None)).
 case G:(strobe x 9 384);last reflexivity.
 have Code:CSRPortWritePolicy.CSRPortWritePolicy.code 9 384 by repeat split;reflexivity.
 rewrite (EventReplayUniformWrite.operand snap port 9 Code G). reflexivity.
Qed.
Local Notation pick:=EventReplayUniformRoute.pick.
Local Notation addr:=CSRPortUniform.CSRPortUniform.number.
Local Notation group_on:=EventReplayUniformRoute.group_on.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation select_value:=EventReplayUniformRoute.choose_value.

Definition route sup y f prev:=
 let d:=branch (hit y (addr sup)) (Some (Access Satp (drive f y))) prev in
 let accepted:=match f with
 | RW=>(branch (active y 30666%num) (branch (active y 30706%num) d prev) prev)
 | RS=>(branch (active y 28500%num) (branch (active y 28538%num) (branch (active y 28545%num) d prev) prev) prev)
 | RC=>(branch (active y 26329%num) (branch (active y 26368%num) (branch (active y 26375%num) d prev) prev) prev)
 | RWI=>(branch (active y 24129%num) (branch (active y 24168%num) d prev) prev)
 | RSI=>(branch (active y 21965%num) (branch (active y 22003%num) (branch (active y 22008%num) d prev) prev) prev)
 | RCI=>(branch (active y 19631%num) (branch (active y 19670%num) (branch (active y 19676%num) d prev) prev) prev)
 end in branch (group_on f y) accepted prev.
Lemma two (g a b h:bool) (d p:option command):
 branch g (branch a (branch b (branch h d p) p) p) p=
 if g && (a && b) && h then d else p.
Proof. by destruct g,a,b,h. Qed.
Lemma three (g a b c h:bool) (d p:option command):
 branch g (branch a (branch b (branch c (branch h d p) p) p) p) p=
 if g && (a && b && c) && h then d else p.
Proof. by destruct g,a,b,c,h. Qed.
Lemma chooses sup y f prev:route sup y f prev=
 if pick sup y f then Some (Access Satp (drive f y)) else prev.
Proof.
 unfold route,EventReplayUniformRoute.pick. destruct f;cbn [CSRPortWritePolicy.CSRPortWritePolicy.permit];
 [apply two|apply three|apply three|apply two|apply three|apply three].
Qed.
Definition raw sup y:= 
 let qRW:=route sup y RW None in
 let qRS:=route sup y RS qRW in
 let qRC:=route sup y RC qRS in
 let qRWI:=route sup y RWI qRC in
 let qRSI:=route sup y RSI qRWI in
 let qRCI:=route sup y RCI qRSI in
qRCI.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation y:=(C.current_values state).
Lemma step sup f old:rv64 y ->
 option_map datum (route sup y f old)=EventReplayUniformRoute.choose_value sup y f (option_map datum old).
Proof.
 move=> Mode. rewrite chooses /EventReplayUniformRoute.choose_value.
 case G:(pick sup y f);last reflexivity.
 have /andP[_ H]:=G.
 have A:=CSRPortPlainAccess.CSRPortPlainAccess.selected_address y (addr sup)
   (proj2 (FixedCSRGuards.FixedCSRGuards.address snap)) H.
 have Eq:Store.acc 19671%num y=CSRPortUniform.CSRPortUniform.addr sup:=A.
 exact (f_equal (@Some bits) (EventReplayUniformWrite.compute_r snap sup f Mode Eq)).
Qed.
Theorem ordinary sup:rv64 y->option_map datum (raw sup y)=EventReplayUniformRoute.value sup y.
Proof.
 move=> Mode. rewrite /raw /EventReplayUniformRoute.value.
 rewrite (step sup RCI _ Mode).
 rewrite (step sup RSI _ Mode).
 rewrite (step sup RWI _ Mode).
 rewrite (step sup RC _ Mode).
 rewrite (step sup RS _ Mode).
 rewrite (step sup RW _ Mode).
 reflexivity.
Qed.
End Current.
Definition report y:=if active y 11610%num then EventReplayUniformRoute.value port y else None.
Lemma classified y:satp_reference y=branch (active y 11610%num) (raw port y) None.
Proof. reflexivity. Qed.
Lemma reported {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let y:=C.current_values state in (active y 11610%num=true->rv64 y) ->
 option_map datum (satp_reference y)=report y.
Proof.
 move=> y Warm. rewrite classified /branch /report. case L:(active y 11610%num);last reflexivity.
 exact (ordinary snap port (Warm L)).
Qed.
Definition processor:=LatestVisibleWrite.latest issue norm (zeros 64).
Fixpoint reference (clock:bool) (stores:seq Store.t):bits:=
 if stores is y::past then
 if clock && active y 10444%num then zeros 64 else
 if report y is Some d then norm d else reference true past
 else zeros 64.
Definition boundary stores:=processor (behead (behead stores))=reference false stores.
Lemma left choices initial stores:forall xs states,RFObservation.logged choices initial xs states stores ->
 processor stores=core stores.
Proof.
 induction stores as [|x past IH];first by intros;reflexivity.
 move=> xs states Log.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst x. have Snap:=RFStorage.snapshot v.
 unfold processor,core. cbn [LatestVisibleWrite.latest]. rewrite (actual Snap).
 case:(dport (lane_store v));first reflexivity. exact (IH _ _ Old).
Qed.
Lemma delivery (clock:bool) y past:
 (if clock then spec (y::past) else visible (y::past))=
 if clock && active y 10444%num then zeros 64 else
 if option_map datum (satp_reference y) is Some d then norm d else spec past.
Proof.
 destruct clock;unfold spec,visible,samples_at_output,tagged;
 cbn [List.map LatestVisibleWrite.latest];unfold rport;cbn [fst snd];case:(active y 10444%num);reflexivity.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Lemma right stores:forall xs states rest (clock:bool),RFObservation.logged choices initial xs states stores ->
 samples inputs=cat xs rest ->
 reference clock stores=(if clock then spec stores else visible stores).
Proof.
 induction stores as [|y past IH].
 - move=> xs states rest clock _ _. destruct clock;reflexivity.
 move=> xs states rest clock Log Whole.
 have [p [prev [i [v [Old [Y [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst y. have Snap:=RFStorage.snapshot v.
 have Cut:samples inputs=cat p (i::rest) by rewrite Whole Full cat_rcons.
 have [_ [_ High]]:=CSRPortModeTime.CSRPortModeTime.timing _ _ _ _ _ _ Run Cut.
 have Trace:=CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Old.
 have Warm:active (lane_store v) 11610%num=true ->FixedCSRXLen.FixedCSRXLen.rv64 (lane_store v).
 { move=> Live. destruct p as [|first tail].
   - have Nil:prev=initial.
     { unfold ProtocolRun.execute in Trace. cbn [R.execute_samples] in Trace. by injection Trace. }
     rewrite Nil in EX.
     have Off:=proj1 (proj2 (CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init) i _ EX).
     have Fire:=EventPortCommit.EventPortCommit.from_reference Snap (negbTE Live).
     by rewrite (Off _ (S.root Snap)) in Fire.
   have Prev:=CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first tail _ Init High Trace.
   have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Prev EX) _ (S.root Snap).
   by rewrite /FixedCSRXLen.FixedCSRXLen.rv64 /lane_store Hist. }
 cbn [reference]. rewrite delivery (reported Snap Warm) (IH _ _ _ true Old Cut). reflexivity.
Qed.
Lemma equivalence stores:RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 (preserved stores <->boundary stores).
Proof.
 move=> Log. have [xs [s L]]:=EventReplayCauseISA.smaller _ _ _ _ _ Log.
 have [ys [t P]]:=EventReplayCauseISA.smaller _ _ _ _ _ L.
 have End:samples inputs=cat (samples inputs) [::] by rewrite cats0.
 rewrite /boundary (left _ _ _ _ _ P) (right _ _ _ _ false Log End).
 split;first by move=> [_ H];exact (proj1 (whole _) H).
 move=> Same. split;last exact (proj2 (whole _) Same).
 have [_ [_ [M _]]]:=RFJointSatpLedger.history _ _ _ _ _ _ Init Log.
 by rewrite -Same.
Qed.
End Run.
Definition rule choices inputs result:=forall initial stores state,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled CSR_satp choices (R.observation_phase inputs) state ->
 boundary stores.
Theorem iff19 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_68_19 choices (R.observation_phase inputs) (C.final_state result)
  <->rule choices inputs result).
Proof.
 move=> Run. refine (iff_trans (RFJointSatpLedger.run_iff _ _ _ Run) _).
 split;move=> H initial stores state Init Log Root On.
 - exact (proj1 (equivalence _ _ _ Run _ Init _ Log) (H _ _ _ Init Log Root On)).
 exact (proj2 (equivalence _ _ _ Run _ Init _ Log) (H _ _ _ Init Log Root On)).
Qed.

Print Assumptions iff19.
End EventReplaySatpISA.
