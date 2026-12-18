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
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortOpcode CSRPortPattern CSRPortDecoderPaths CSRPortNonzero CSRPortQueueRead
 CSRPortQueuePush CSRPortIssueRegisters CSRPortIssueCapture CSRPortLoggedIssue
 RFPortObservation RFPortCSRHistory EventPortSignals CSRPortHistoryExtras RFPortProduct.
From NutFixed Require Import DUTAdd64Cone CSRPortEventClear CSRPortEventTrace CSRPortDecoderOverride CSRPortDecoderFault.
From NutFixed Require Import CSRPortCommandTable CSRPortCommandOverride CSRPortCommandInputs CSRPortThreeView RFPortCSRRight
 CSRPortIdleTypes CSRPortIdleWiring CSRPortXRetDUT.
From NutFixed Require Import CSRPortCommandEX CSRPortXRetLocal CSRPortCommitReady.
From NutFixed Require Import CSRPortXRetIssued CSRPortCommandReady CSRPortCommandOrigin CSRPortCommandRoute CSRPortCommandFlag
 CSRPortEventPacked CSRPortEventPacket CSRPortEventQueueRead.
Module CSRPortXRetVector.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 CSRPortCommandTable.CSRPortCommandTable CSRPortData.CSRPortData CSRPortXRetLocal.CSRPortXRetLocal.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma not_nop op:bits32 op<>from_nat 32 19.
Proof. by destruct op;vm_compute;discriminate. Qed.
Section Commit.
Context {choices p1 p2 older i0 s0 i1 s1 i2 s2} (xs:seq C.sample)
 (v:edge_view choices (F.Cycle (size xs)) older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Variables (init:seq (VarOrder.T*bits)) (start:C.circuit_state)
 (past:seq Store.t).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Hypothesis Log:logged choices start xs older past.
Hypothesis EX:R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0.
Let Full:=RFObservation.append _ _ _ _ _ _ _ _ Log EX (view_root v).
Hypothesis Pass:CSRPortEventClear.CSRPortEventClear.pass (CSRPortEventTrace.CSRPortEventTrace.origin past).
Hypothesis Live:active y 11610%num=true.
Theorem vector op : compact op=false -> Store.acc 19145%num y=bits32 op ->
 nth false (Store.acc 78466%num x) 2=false.
Proof.
 move=> Non Code.
 have Jump:=CSRPortXRetIssued.CSRPortXRetIssued.command_path v w u _ _ _ _ Init Full Pass Live op Non Code.
 have [Ready Idle]:=CSRPortXRetDUT.CSRPortXRetDUT.run (PCPortRegisters.PCPortRegisters.snap v) _ Jump.
 have [Unit Op]:=CSRPortCommandReady.CSRPortCommandReady.reverse (PCPortRegisters.PCPortRegisters.snap v) Ready.
 have [ph [st [te [ss [p [f [Pkt [Push [Origin [At0 _]]]]]]]]]]:=
  CSRPortCommandOrigin.CSRPortCommandOrigin.classify _ _ _ _ _ _ _ Init Full Unit Op Pass.
 have [Sel Valid]:=CSRPortCommandRoute.CSRPortCommandRoute.selected Pkt f _ _ Push.
 subst p.
 have Pass0:=Pass. rewrite Origin in Pass0.
 have Clear:=CSRPortEventClear.CSRPortEventClear.clear Pkt true Pass0.
 have NotNop:Store.acc 19145%num y<>from_nat 32 19 by rewrite Code;exact (CSRPortXRetIssued.CSRPortXRetIssued.not_nop op).
 have [Eq _]:=CSRPortThreeView.CSRPortThreeView.committed v w u (negbTE Live) NotNop.
 rewrite Eq At0 in Code.
 have Pattern:=CSRPortCommandInputs.CSRPortCommandInputs.lift op _ Non Code.
 have [_ Decode]:=CSRPortCommandOverride.CSRPortCommandOverride.overrides Pkt true op Pattern.
 have [Kind _]:=Decode (CSRPortDecoderFault.CSRPortDecoderFault.normal Pkt true Clear).
 have Off:=CSRPortCommandFlag.CSRPortCommandFlag.flag Pkt false Clear Valid Kind.
 have Sync:=@CSRPortEventPacked.CSRPortEventPacked.synchronous _ _ _ _ _ _ Init Log _ _ _ v.
 rewrite Sync Origin.
 change ((active x 78525%num || CSRPortEventPacket.CSRPortEventPacket.value
 CSRPortEventQueueRead.CSRPortEventQueueRead.Flag25 (Some (C.current_values st,true)))=false).
 by rewrite Idle Off.
Qed.
Theorem mismatch_m: Store.acc 19145%num y=bits32 Mret -> non_machine y ->
 nth false (Store.acc 78466%num x) 2=false /\ active y 65837%num=true.
Proof.
 move=> Code Bad. split;first exact (vector Mret Logic.eq_refl Code).
 exact (proj2 (proj2 (CSRPortXRetIssued.CSRPortXRetIssued.illegal_m v w u _ _ _ _ Init Full Pass Live Code Bad))).
Qed.
Theorem mismatch_s: Store.acc 19145%num y=bits32 Sret -> forbidden_s y ->
 nth false (Store.acc 78466%num x) 2=false /\ active y 65837%num=true.
Proof.
 move=> Code Bad. split;first exact (vector Sret Logic.eq_refl Code).
 exact (proj2 (proj2 (CSRPortXRetIssued.CSRPortXRetIssued.illegal_s v w u _ _ _ _ Init Full Pass Live Code Bad))).
Qed.
End Commit.
Print Assumptions mismatch_m.
Print Assumptions mismatch_s.
End CSRPortXRetVector.
