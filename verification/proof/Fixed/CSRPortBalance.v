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
From NutFixed Require Import CSRPortModeTime CSRPortModeDriver CSRPortModeLogic CSRPortModeRegisters.
From NutFixed Require Import CSRPortModeHistory.
From NutFixed Require Import CSRPortPrefixWalk CSRPortHistoryPairs CSRPortGroupPrefix CSRPortResetRun CSRPortResetLift
 RFPortObservation RFPortJoint.
Module CSRPortBalance.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic
 CSRPortModeDriver.CSRPortModeDriver.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortModeHistory.CSRPortModeHistory.
Import CSRPortHistoryPairs.CSRPortHistoryPairs CSRPortPrefixWalk.CSRPortPrefixWalk
 CSRPortResetLift.CSRPortResetLift CSRPortResetRun.CSRPortResetRun.
Definition pair s0 s1:=invSync (Some s0) s1 /\ invState (Some s0) s1.
Definition mode x y:=active y 11610%num=true -> relation x y.
Definition response choices rule start path s0 s1 s2 x y :=
 smaller choices rule start path s2 -> pair s0 s1 -> mode x y ->
 issueSync (Some x) y /\ issueState (Some x) y.
Definition pulse (_:C.circuit_state) (_:seq C.sample) s0 s1 (_:C.circuit_state) x y :=
 active x 76042%num=false -> relation x y -> pair s0 s1 -> links x y.
Definition derived choices rule start path s0 s1 s2 x y :=
 smaller choices rule start path s2 -> pair s0 s1 /\ mode x y /\ dut x=reference y.
Theorem walk choices rule inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs (response choices rule) ->
 windows choices inputs pulse -> windows choices inputs (derived choices rule).
Proof.
 move=> Run Request Prior start xs. elim/last_ind: xs=>[|xs h IH].
 - move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
   change (Some start=Some older) in Trace. have Eq:=Some_inj Trace. subst older.
   split.
   + split.
     * exact (CSRPortGroupPrefix.CSRPortGroupPrefix.base issueSync invSync idleSync nextSync
          choices inputs result start i0 i1 (i2::rest) s0 s1 Run Init Split EX Mid).
     * exact (CSRPortGroupPrefix.CSRPortGroupPrefix.base issueState invState idleState nextState
          choices inputs result start i0 i1 (i2::rest) s0 s1 Run Init Split EX Mid).
   have [ColdW ColdU]:=startup v w u _ Init EX Mid.
   have [Reset Hi]:=sampled v _ _ Run Split EX.
   have Off:=late [::] v w u Run Split WB.
   split;first by rewrite /mode ColdU.
   apply (CSRPortModeLogic.CSRPortModeLogic.reset _ _ Reset Off ColdU).
   rewrite (carry_ref w u) /reference ColdW (carry_ref v w) /reference Hi.
   by case:(active (lane_store w) 10444%num).
 - rewrite !size_rcons.
   move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
   unfold ProtocolRun.execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] 0%num xs start)=>[before|] in Trace;last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before h false)=>[next|] in Trace;last discriminate.
   change (Some next=Some older) in Trace. have Eq:=Some_inj Trace. subst next.
   have [p _]:=successful_edge_view _ _ _ _ _ Ev.
   have Was:samples inputs=cat xs (h::i0::i1::i2::rest).
   { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
   have All:checked choices rule start (rcons (rcons (rcons xs h) i0) i1) s1.
   { move=> entries Log.
     have A:=RFObservation.append choices start (rcons (rcons (rcons xs h) i0) i1) s1 entries.
     rewrite !size_rcons in A.
     exact (Short _ _ (A _ _ _ Log WB (view_root u))). }
   have Earlier:=weaken _ _ _ _ _ All.
   have [Prev [Aligned Val]]:=IH h i0 i1 (i2::rest) before older s0 s1 p v w Init Was Pre Ev EX Mid Earlier.
   have [Sync State]:=Request start xs h i0 i1 (i2::rest) before older s0 s1 p v w Init Was Pre Ev EX Mid Earlier Prev Aligned.
   have Q:monitored issueSync (Some older) (Some s0) s1.
   { rewrite /monitored (view_root w) /values (view_root p). exact Sync. }
   have P:monitored issueState (Some older) (Some s0) s1.
   { rewrite /monitored (view_root w) /values (view_root p). exact State. }
   have Current:pair s0 s1.
   { split.
     - exact (CSRPortGroupPrefix.CSRPortGroupPrefix.advance issueSync invSync nextSync
          choices inputs result xs h i0 i1 (i2::rest) older s0 s1 Run Was EX Mid (proj1 Prev) Q).
     - exact (CSRPortGroupPrefix.CSRPortGroupPrefix.advance issueState invState nextState
          choices inputs result xs h i0 i1 (i2::rest) older s0 s1 Run Was EX Mid (proj2 Prev) P). }
   split;first exact Current.
   have Same:relation (lane_store v) (lane_store u).
   { by rewrite /relation (carry_dut p v) (carry_ref w u). }
   split;first exact (fun _=>Same).
   have R0:=proj1 (sampled v _ _ Run Split EX). rewrite size_rcons in R0.
   have At:samples inputs=cat (rcons (rcons (rcons xs h) i0) i1) (i2::rest).
   { by rewrite Split -!cats1 -!mathcomp.ssreflect.seq.catA. }
   have R2:=proj2 (sampled u _ _ Run At WB). rewrite !size_rcons in R2.
   have Ctrl:=Prior start (rcons xs h) i0 i1 i2 rest older s0 s1 s2.
   rewrite size_rcons in Ctrl.
   have Link:=Ctrl v w u Init Split (extend _ _ _ _ _ _ Pre Ev) EX Mid WB R0 Same Current.
   exact (step _ _ R2 R0 Link Same).
Qed.
Print Assumptions walk.
End CSRPortBalance.
