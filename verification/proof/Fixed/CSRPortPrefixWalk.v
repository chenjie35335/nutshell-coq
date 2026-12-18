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
From NutFixed Require Import CSRPortPrefixBase RFPortObservation RFPortJoint RFPortJointCycle CSRPortLog.
Module CSRPortPrefixWalk.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPlainInduct.CSRPortPlainInduct CSRPortModeTime.CSRPortModeTime
 CSRPortPrefixBase.CSRPortPrefixBase RFObservation.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition smaller choices rule start path final :=
 forall u prior, logged choices start path final (u::prior) ->
 RFJointCycle.all_before rule prior.
Definition target choices rule start path s0 s1 s2 (_ _:Store.t) :=
 smaller choices rule start path s2 -> conditional (Some s0) (Some s1) s2.
Definition checked choices rule start path final :=
 forall prior, logged choices start path final prior -> RFJointCycle.all_before rule prior.
Lemma unique choices rule start path final stores :
 logged choices start path final stores -> RFJointCycle.all_before rule stores ->
 checked choices rule start path final.
Proof.
 move=> L Old prior Q. rewrite (CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Q L). exact Old.
Qed.
Lemma weaken choices rule start path final :
 checked choices rule start path final -> smaller choices rule start path final.
Proof. move=> All u prior Hist e Member. exact (proj1 (All _ Hist e Member)). Qed.
Lemma shorten choices rule start path previous sample final :
 R.eval_module choices (F.Cycle (size path)) 1 [::lo_module_0] 0%num [::] previous sample false=Some final ->
 checked choices rule start (rcons path sample) final -> checked choices rule start path previous.
Proof.
 move=> Eval All prior Log.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 exact (weaken _ _ _ _ _ All _ _ (RFObservation.append _ _ _ _ _ _ _ _ Log Eval (view_root v))).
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
 checked choices rule start (rcons (rcons xs i0) i1) s1 -> ready_pair s0 s1.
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
      (weaken _ _ _ _ _ Old).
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
 live (Some s0) s1.
Proof.
 move=> Run All Init Split Trace EX Mid Log Prior.
 have [_ [_ Live]]:=prefix _ _ _ _ _ Run All Init _ _ _ _ _ _ _ Split Trace EX Mid (unique _ _ _ _ _ _ Log Prior).
 exact Live.
Qed.
Print Assumptions live_prefix.
End CSRPortPrefixWalk.
