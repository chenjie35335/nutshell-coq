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
Module CSRPortModeHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic
 CSRPortModeDriver.CSRPortModeDriver.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition control (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y :=
 active x 76042%num=false -> links x y.
Definition relation x y := Store.acc 76658%num x=Store.acc 19164%num y.
Definition invariant (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y :=
 (active y 11610%num=true -> relation x y) /\ dut x=reference y.
Lemma carry_ref {choices pa pb prev i a j b}
 (v:edge_view choices pa prev i a) (w:edge_view choices pb a j b) :
 Store.acc 19164%num (lane_store w)=reference (lane_store v).
Proof.
 have D:=CSRPortModeRegisters.CSRPortModeRegisters.carry w CSRPortModeRegisters.CSRPortModeRegisters.Spec _ (view_root v).
 cbn [CSRPortModeRegisters.CSRPortModeRegisters.reg] in D.
 have A:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap w.
 rewrite /lane_store (current A). unfold lane_store in D.
 rewrite D (spec_next v). exact (normalized_ref (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v)).
Qed.
Lemma carry_dut {choices pa pb prev i a j b}
 (v:edge_view choices pa prev i a) (w:edge_view choices pb a j b) :
 Store.acc 76658%num (lane_store w)=dut (lane_store v).
Proof.
 exact (Logic.eq_trans (CSRPortModeRegisters.CSRPortModeRegisters.carry w
  CSRPortModeRegisters.CSRPortModeRegisters.Dut _ (view_root v)) (dut_next v)).
Qed.
Lemma extend choices start xs prev sample states :
 ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev sample false = Some states ->
 ProtocolRun.execute choices start (rcons xs sample) states.
Proof.
 rewrite /ProtocolRun.execute -cats1 R.execute_samples_append add0n.
 move=> -> E.
 exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) E).
Qed.
Lemma late {choices inputs result} (xs:seq C.sample) {i0 i1 i2 rest older s0 s1 s2}
 (v:edge_view choices (F.Cycle (size xs)) older i0 s0)
 (w:edge_view choices (F.Cycle (size xs).+1) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size xs).+2) s1 i2 s2) :
 generated_lo_run choices inputs=Some result ->
 samples inputs=cat xs (i0::i1::i2::rest) ->
 R.eval_module choices (F.Cycle (size xs).+2) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 active (lane_store u) 10444%num=false.
Proof.
 move=> Run Split WB.
 have At:samples inputs=cat (rcons (rcons xs i0) i1) (i2::rest).
 { by rewrite Split -!cats1 -!mathcomp.ssreflect.seq.catA. }
 have Low:=proj2 (sampled u _ _ Run At WB). by rewrite !size_rcons in Low.
Qed.
Theorem walk choices inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs control -> windows choices inputs invariant.
Proof.
 move=> Run Prior start xs. elim/last_ind: xs=>[|xs h IH].
 - move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
   change (Some start=Some older) in Trace. have Eq:=Some_inj Trace. subst older.
   have [ColdW ColdU]:=startup v w u _ Init EX Mid.
   have [Reset Hi]:=sampled v _ _ Run Split EX.
   have Off:=late [::] v w u Run Split WB.
   split;first by rewrite ColdU.
   apply (CSRPortModeLogic.CSRPortModeLogic.reset _ _ Reset Off ColdU).
   rewrite (carry_ref w u) /reference ColdW (carry_ref v w) /reference Hi.
   by case:(active (lane_store w) 10444%num).
 - rewrite !size_rcons.
   move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
   unfold ProtocolRun.execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] 0%num xs start)=>[before|] in Trace;last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before h false)=>[next|] in Trace;last discriminate.
   change (Some next=Some older) in Trace. have Eq:=Some_inj Trace. subst next.
   have [p _]:=successful_edge_view _ _ _ _ _ Ev.
   have Was:samples inputs=cat xs (h::i0::i1::i2::rest).
   { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
   have [_ Val]:=IH h i0 i1 (i2::rest) before older s0 s1 p v w Init Was Pre Ev EX Mid.
   have Same:relation (lane_store v) (lane_store u).
   { by rewrite /relation (carry_dut p v) (carry_ref w u). }
   split;first exact (fun _=>Same).
   have R0:=proj1 (sampled v _ _ Run Split EX). rewrite size_rcons in R0.
   have At:samples inputs=cat (rcons (rcons (rcons xs h) i0) i1) (i2::rest).
   { by rewrite Split -!cats1 -!mathcomp.ssreflect.seq.catA. }
   have R2:=proj2 (sampled u _ _ Run At WB). rewrite !size_rcons in R2.
   have Ctrl:=Prior start (rcons xs h) i0 i1 i2 rest older s0 s1 s2.
   rewrite size_rcons in Ctrl.
   have Link:=Ctrl v w u Init Split (extend _ _ _ _ _ _ Pre Ev) EX Mid WB R0.
   exact (step _ _ R2 R0 Link Same).
Qed.
Print Assumptions walk.
End CSRPortModeHistory.
