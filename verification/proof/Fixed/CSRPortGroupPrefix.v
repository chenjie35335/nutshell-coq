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
From NutFixed Require Import CSRPortPlainInduct CSRPortResetRun CSRPortModeTime.
From NutFixed Require CSRPortPlainWalk.
From NutFixed Require Import CSRPortGroupWalk CSRPortResetLift CSRPortActivity CSRPortPrefixWalk
 RFPortObservation RFPortJoint RFPortJointCycle.
Module CSRPortGroupPrefix.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortResetRun.CSRPortResetRun CSRPortResetFacts.CSRPortResetFacts
 CSRPortWindow.CSRPortWindow CSRPortModeTime.CSRPortModeTime CSRPortResetLift.CSRPortResetLift
 CSRPortPrefixWalk.CSRPortPrefixWalk RFObservation.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Group.
Variable issue:option Store.t -> Store.t -> Prop.
Variable inv:option C.circuit_state -> C.circuit_state -> Prop.
Hypothesis idle : forall q s, CSRPortActivity.CSRPortActivity.inactive q s -> issue q s.
Hypothesis step : forall choices phase previous sample (flag:bool) states older,
 (if flag then older=None else inv older previous) ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample flag=Some states ->
 gate older (if flag then None else Some previous) states ->
 monitored issue older (if flag then None else Some previous) states ->
 inv (if flag then None else Some previous) states.
Definition target choices rule start path s0 s1 s2 (_ _:Store.t) :=
 smaller choices rule start path s2 -> inv (Some s0) s1 -> monitored issue (Some s0) (Some s1) s2.
Lemma base choices inputs result start i0 i1 rest s0 s1 :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs = i0::i1::rest ->
 R.eval_module choices (F.Cycle 0) 1 [::lo_module_0] 0%num [::] start i0 false=Some s0 ->
 R.eval_module choices (F.Cycle 1) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 inv (Some s0) s1.
Proof.
 move=> Run Init Split EX Mid.
 have [Bound [At High]]:=timing choices inputs result [::] i0 (i1::rest) Run Split.
 have [Bound1 [At1 _]]:=timing choices inputs result [::i0] i1 rest Run Split.
 have Low:C.lookup 2%num i1=Some [::false].
 { rewrite At1. exact (ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Bound1). }
 rewrite /ProtocolRun.initial_run Split in Init.
 change (R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] i0 true=Some start) in Init.
 have [I [RI DI]]:=sample_reset _ _ _ _ _ _ true Init High.
 have [A [RA DA]]:=sample_reset _ _ _ _ _ _ true EX High.
 have [B [RB DB]]:=sample_reset _ _ _ _ _ _ false Mid Low.
 have [Init0 More]:=CSRPortResetWarm.CSRPortResetWarm.startup choices _ _ Init.
 have [Idle0 Later]:=More _ _ EX. have Idle1:=Later _ _ Mid.
 have CI:cold (values (Some start))=true by rewrite /values RI;exact (proj1 DI).
 have CA:cold (values (Some s0))=true by rewrite /values RA;exact (proj1 DA).
 have GI:=early None None _ _ _ RI DI Init0 Logic.eq_refl Logic.eq_refl (fun _=>Logic.eq_refl).
 have GA:=early None (Some start) _ _ _ RA DA Idle0 Logic.eq_refl CI (fun _=>Logic.eq_refl).
 have GB:=early (Some start) (Some s0) _ _ _ RB DB Idle1 CI CA ltac:(by rewrite /values RA).
 have QI:=CSRPortGroupWalk.CSRPortGroupWalk.start_req issue idle None None _ _ _ _ _ _ Init Init0 Logic.eq_refl.
 have QA:=CSRPortGroupWalk.CSRPortGroupWalk.start_req issue idle None (Some start) _ _ _ _ _ _ EX Idle0 Logic.eq_refl.
 have QB:=CSRPortGroupWalk.CSRPortGroupWalk.start_req issue idle (Some start) (Some s0) _ _ _ _ _ _ Mid Idle1 CI.
 have LI:=step _ _ _ _ true _ None Logic.eq_refl Init GI QI.
 have LA:=step _ _ _ _ false _ None LI EX GA QA.
 exact (step _ _ _ _ false _ (Some start) LA Mid GB QB).
Qed.
Lemma advance choices inputs result (xs:seq C.sample) i0 i1 i2 rest s0 s1 s2 :
 generated_lo_run choices inputs=Some result ->
 samples inputs=cat xs (i0::i1::i2::rest) ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 R.eval_module choices (F.Cycle (size xs).+2) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 inv (Some s0) s1 -> monitored issue (Some s0) (Some s1) s2 -> inv (Some s1) s2.
Proof.
 move=> Run Split Mid WB Live Next.
 have At1:samples inputs=cat (rcons xs i0) (i1::i2::rest).
 { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
 have At2:samples inputs=cat (rcons (rcons xs i0) i1) (i2::rest).
 { by rewrite Split -!cats1 -!mathcomp.ssreflect.seq.catA. }
 have [N1 [T1 _]]:=timing _ _ _ _ _ _ Run At1.
 have [N2 [T2 _]]:=timing _ _ _ _ _ _ Run At2.
 have Low1:C.lookup 2%num i1=Some [::false].
 { rewrite T1. have E:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ N1. rewrite !size_rcons. rewrite !size_rcons in E. exact E. }
 have Low2:C.lookup 2%num i2=Some [::false].
 { rewrite T2. have E:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ N2. rewrite !size_rcons. rewrite !size_rcons in E. exact E. }
 have [m [Root1 [R1 _]]]:=sample_reset _ _ _ _ _ _ _ Mid Low1.
 have [s [Root [Reset [Master [Sync _]]]]]:=sample_reset _ _ _ _ _ _ _ WB Low2.
 have Prior:cold (values (Some s1))=false by rewrite /values Root1; exact R1.
 have G:gate (Some s0) (Some s1) s2.
 { rewrite /gate Root. split;last exact (fun _=>Prior).
   split;first by rewrite Reset. split.
   - move=> Empty. rewrite Empty in Prior. discriminate Prior.
   split;first by rewrite Prior.
   split;first exact (fun _=>Prior).
   exact (Logic.eq_trans Master (Logic.eq_sym Reset)). }
 exact (step _ _ _ _ false _ (Some s0) Live WB G Next).
Qed.
Theorem prefix choices rule inputs result start :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs (target choices rule) ->
 ProtocolRun.initial_run choices inputs start ->
 forall (xs:seq C.sample) i0 i1 rest older s0 s1,
 samples inputs=cat xs (i0::i1::rest) ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 checked choices rule start (rcons (rcons xs i0) i1) s1 -> inv (Some s0) s1.
Proof.
 move=> Run All Init xs. elim/last_ind:xs=>[|xs h IH].
 - move=> i0 i1 rest older s0 s1 Split Trace EX Mid _.
   change (Some start=Some older) in Trace. have Eq:=Some_inj Trace. subst older.
   exact (base _ _ _ _ _ _ _ _ _ Run Init Split EX Mid).
 - rewrite !size_rcons.
   move=> i0 i1 rest older s0 s1 Split Trace EX Mid Old.
   unfold ProtocolRun.execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] 0%num xs start)=>[before|] in Trace;last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before h false)=>[next|] in Trace;last discriminate.
   change (Some next=Some older) in Trace. have Eq:=Some_inj Trace. subst next.
   have [p _]:=successful_edge_view _ _ _ _ _ Ev.
   have [v _]:=successful_edge_view _ _ _ _ _ EX.
   have [w _]:=successful_edge_view _ _ _ _ _ Mid.
   have Was:samples inputs=cat xs (h::i0::i1::rest).
   { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
   have Past:=shorten choices rule start (rcons (rcons xs h) i0) s0 i1 s1.
   rewrite !size_rcons in Past.
   have Pair:=IH h i0 (i1::rest) before older s0 Was Pre Ev EX (Past Mid Old).
   have Update:=All start xs h i0 i1 rest before older s0 s1 p v w Init Was Pre Ev EX Mid
      (weaken _ _ _ _ _ Old) Pair.
   exact (advance _ _ _ _ _ _ _ _ _ _ _ Run Was EX Mid Pair Update).
Qed.
Theorem live_prefix choices rule inputs result start (xs:seq C.sample) i0 i1 rest older s0 s1 stores :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs (target choices rule) ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs (i0::i1::rest) ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 logged choices start (rcons (rcons xs i0) i1) s1 stores ->
 RFJointCycle.all_before rule stores ->
 inv (Some s0) s1.
Proof.
 move=> Run All Init Split Trace EX Mid Log Prior.
 have Live:=prefix _ _ _ _ _ Run All Init _ _ _ _ _ _ _ Split Trace EX Mid (unique _ _ _ _ _ _ Log Prior).
 exact Live.
Qed.
End Group.
Print Assumptions live_prefix.
End CSRPortGroupPrefix.
