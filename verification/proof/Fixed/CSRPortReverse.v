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
From NutFixed Require Import CSRPortUnitInstruction CSRPortQueueDecode CSRPortDecoderPaths CSRPortCandidate CSRPortForward
 CSRPortInverse CSRPortStandard CSRPortOpcode CSRPortTransaction.
From NutFixed Require Import EventPortSignals EventPortDelay.
Module CSRPortReverse.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode CSRPortTransaction.CSRPortTransaction
 CSRPortQueueDecode.CSRPortQueueDecode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortStandard.CSRPortStandard.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma equal_instruction :
 active y 11610%num = true -> is_zero (Store.acc 75730%num y) = false ->
 Store.acc 19145%num y = instruction (Store.acc 76035%num x).
Proof.
 move=> Valid Status. have Live:=negbTE Valid.
 have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v w u Live.
 have [_ Transfer]:=EventPortDelay.EventPortDelay.instruction v w u Fire.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have I:=EventPortSignals.EventPortSignals.instruction (PCPortRegisters.PCPortRegisters.snap u) Live Status.
 unfold lane_store in Transfer |- *. by rewrite I Transfer (path_value Snap _ _ _ _ EventPortSignals.EventPortSignals.dut).
Qed.
Theorem classify init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs older ->
 active x 76042%num = false ->
 R.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 C.lookup 2%num i1 = Some [::false] ->
 is_zero (CSRPortCandidate.CSRPortCandidate.candidate x) = false ->
 active y 11610%num = true /\ Store.acc 8366%num x <> zeros 7 /\
 exists issue packet p, from_queue choices start xs issue packet p /\
 Store.acc 76035%num x = C.fit (Fuint 64) (Store.acc (word p) packet) /\
 (custom (Store.acc (word p) packet) \/ exists f,
   opcode (instruction (Store.acc 76035%num x)) = literal32 f /\
   (is_zero (Store.acc 75730%num y) = false -> fetched f y)).
Proof.
 move=> Init Trace Clear Mid Low Hit.
 have Active:=CSRPortForward.CSRPortForward.forward v w u Clear Mid Low Hit.
 have [_ [_ [_ Operate]]]:=CSRPortCandidate.CSRPortCandidate.decode (PCPortRegisters.PCPortRegisters.snap v) Hit.
 have [issue [packet [p [Origin [Class Word]]]]]:=CSRPortUnitInstruction.CSRPortUnitInstruction.owner _ _ _ xs Init _ _ _ _ v Trace Hit.
 split;first exact Active. split;first exact Operate.
 exists issue,packet,p. split; first exact Origin. split;first exact Word.
 case:(standard _ Class)=>[Trap|[f Op]]; first by left.
 right. exists f. split;first by rewrite Word.
 move=> Fetch. split;first exact Active. by rewrite (equal_instruction Active Fetch) Word.
Qed.
End Triple.
Print Assumptions classify.
End CSRPortReverse.
