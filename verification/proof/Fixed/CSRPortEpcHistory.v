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
From NutFixed Require Import CSRPortModeTime CSRPortEpcPaths CSRPortEpcStep.
Module CSRPortEpcHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortModeTime.CSRPortModeTime CSRPortEpcPaths.CSRPortEpcPaths
 CSRPortEpcStep.CSRPortEpcStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition required (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) (_ y:Store.t):=aligned y.
Definition invariant (_:C.circuit_state) (_:seq C.sample) (_ _:C.circuit_state) s2 (_ y:Store.t):=
 saved s2 /\ sources y.
Lemma advance {choices phase prev i next} (v:edge_view choices phase prev i next) :
 saved prev ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev i false=Some next ->
 aligned (lane_store v) -> saved next /\ sources (lane_store v).
Proof.
 move=> Prior Eval Even.
 have Check:forall st,C.state_at [::] next=Some st -> aligned (C.current_values st).
 { move=> st. rewrite (view_root v) => [[<-]]. exact Even. }
 have [Now Cur]:=step _ _ _ _ _ Prior Eval Check.
 exact (conj Now (Cur _ (view_root v))).
Qed.
Theorem walk choices inputs : windows choices inputs required -> windows choices inputs invariant.
Proof.
 move=> Aligned start xs. elim/last_ind: xs=>[|xs h IH].
 - move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
   change (Some start=Some older) in Trace. have Eq:=Some_inj Trace. subst older.
   have [Off1 Off2]:=startup v w u _ Init EX Mid.
   have Z:=proj1 (proj2 (CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init) _ _ EX) _ (view_root v).
   have Off0:active (lane_store v) 11610%num=false.
   { unfold active. case E:(is_zero (Store.acc 11610%num (lane_store v)));first reflexivity.
     have Clash:=EventPortCommit.EventPortCommit.from_reference (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) E.
     by rewrite Z in Clash. }
   have Even s:active s 11610%num=false -> aligned s.
   { move=> Cold Live. by rewrite Cold in Live. }
   have [A _]:=advance v (initial _ _ _ Init) EX (Even _ Off0).
   have [B _]:=advance w A Mid (Even _ Off1).
   exact (advance u B WB (Even _ Off2)).
 - have Here:=Aligned start (rcons xs h). rewrite !size_rcons in Here |- *.
   move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
   have Valid:=Here _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
   unfold ProtocolRun.execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] 0%num xs start)=>[before|] in Trace;last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before h false)=>[next|] in Trace;last discriminate.
   change (Some next=Some older) in Trace. have Eq:=Some_inj Trace. subst next.
   have [p _]:=successful_edge_view _ _ _ _ _ Ev.
   have Was:samples inputs=cat xs (h::i0::i1::i2::rest).
   { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
   have [Val _]:=IH h i0 i1 (i2::rest) before older s0 s1 p v w Init Was Pre Ev EX Mid.
   exact (advance u Val WB Valid).
Qed.
Print Assumptions walk.
End CSRPortEpcHistory.
