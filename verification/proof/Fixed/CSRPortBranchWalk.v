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
From NutFixed Require Import CSRPortEpcHistory CSRPortPCParity PCPortReference PCPortRegisters.
From NutFixed Require CSRPortBranchGate.
Module CSRPortBranchWalk.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortModeTime.CSRPortModeTime CSRPortEpcPaths.CSRPortEpcPaths
 CSRPortEpcStep.CSRPortEpcStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortEpcHistory.CSRPortEpcHistory PCPortReference.PCPortReference.
Definition obligation y:=
 active y 11610%num=true -> active y 19315%num=false ->
 active y 19530%num=false -> CSRPortBranchGate.CSRPortBranchGate.obligation y.
Definition source (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) (_ y:Store.t):=
 obligation y /\ (active y 11610%num=true -> active y 19315%num=true -> lsb (Store.acc 19314%num y)=false).
Definition inv (_:C.circuit_state) (_:seq C.sample) (_ _:C.circuit_state) s2 (_ y:Store.t):=
 (saved s2 /\ sources y) /\ lsb (Store.acc 11601%num y)=false.
Lemma index a: (nth false a 0=false) <-> (lsb a=false).
Proof. by case:a. Qed.
Theorem walk choices inputs result : generated_lo_run choices inputs=Some result ->
 windows choices inputs source -> windows choices inputs inv.
Proof.
 move=> Run Flow start xs. elim/last_ind: xs=>[|xs h IH].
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
   split;first exact (advance u B WB (Even _ Off2)).
   have Hi:=proj2 (sampled v [::] _ Run Split EX).
   have Reset:is_zero (Store.acc 10444%num (lane_store v))=false:=negbTE Hi.
   apply (CSRPortPCParity.CSRPortPCParity.pass w u).
   + have Carry: Store.acc 11601%num (lane_store w)=Store.acc 11601%num (C.next_registers (view_state v)):=
       PCPortRegisters.PCPortRegisters.carry w PCPortRegisters.PCPortRegisters.Arch _ (view_root v).
     by rewrite Carry (next v) /step Reset.
   move=> On. by rewrite Off1 in On.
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
   have [[Val Old] Last]:=IH h i0 i1 (i2::rest) before older s0 s1 p v w Init Was Pre Ev EX Mid.
   have [Jump Vector]:=Flow _ _ _ _ _ _ _ _ _ _ p v w Init Was Pre Ev EX Mid.
   have New:lsb (Store.acc 11601%num (lane_store u))=false.
   { apply (CSRPortPCParity.CSRPortPCParity.pass w u Last).
     move=> Live. split;last exact (Vector Live).
     move=> Ok Nonseq.
     have Machine:=proj1 (index _) (epc _ Old).
     have Now:=CSRPortPCParity.CSRPortPCParity.current w Last.
     exact (CSRPortBranchGate.CSRPortBranchGate.transfer (ActualEdgeSnapshot.ActualEdgeSnapshot.snap w)
       Now Machine (Jump Live Ok Nonseq)). }
   split;last exact New.
   apply (advance u Val WB). move=> _ _ _ _.
   exact (proj2 (index _) (CSRPortPCParity.CSRPortPCParity.current u New)).
Qed.
Print Assumptions walk.
End CSRPortBranchWalk.
