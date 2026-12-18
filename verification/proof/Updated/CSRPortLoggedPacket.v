From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortOpcode CSRPortPattern CSRPortDecoderPaths CSRPortNonzero CSRPortQueueRead
 CSRPortQueuePush CSRPortIssueRegisters CSRPortIssueCapture CSRPortLoggedIssue
 RFPortObservation RFPortCSRHistory RFPortCSRPush RFPortCSRInstruction RFPortLoadHistoryDispatch RFPortProduct.
Module CSRPortLoggedPacket.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma latest stores issue : RFCSRIssue.issued stores = Some issue ->
 exists stalls tail, stores = cat stalls (issue::tail) /\
  List.Forall (fun z=>is_zero (Store.acc 8924%num z) = true) stalls.
Proof.
 elim:stores=>[|s ss IH];first discriminate.
 cbn [RFCSRIssue.issued]. case Idle:(is_zero _).
 - move=> H. have [stalls [tail [Eq Quiet]]]:=IH H.
   exists (s::stalls),tail. split; first by rewrite Eq. constructor;assumption.
 - move=> [= <-]. exists [::],ss. split; first reflexivity. constructor.
Qed.
Lemma project {choices phase prev sample states}
 (v:edge_view choices phase prev sample states) start xs past issue f pkt p op :
 logged choices start xs prev past ->
 RFCSRIssue.issued past=Some issue -> RFCSRPush.issued f past=Some (pkt,p) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 opcode (instruction (Store.acc 76023%num (lane_store v))) = literal32 op ->
 Store.acc 8366%num (lane_store v) <> zeros 7 ->
 pattern op (Store.acc (word p) pkt) /\
 C.fit (Fuint 7) (decoded Op p pkt) <> zeros 7.
Proof.
 move=> Log Issued Push Pos Code NZ.
 have Fields:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Pos _ _ Log.
 have [Ex _]:=RFCSRIssue.ports _ _ _ _ _ _ _ _ _ v Log Issued.
 have Fnc:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Log Func.
 have [ph [st [te [ss [Snap Eq]]]]]:=RFCSRInstruction.logged_snap choices start _ _
    (RFCSRInstruction.issued _ _ _ _ Push) _ _ Log.
 subst pkt. split.
 - have I:Store.acc 76023%num (lane_store v) = C.fit (Fuint 64) (Store.acc (output Instruction) issue) := Ex.
   rewrite I (Fields Instruction) (word_value Snap) fitted_twice in Code.
   exact (CSRPortPattern.CSRPortPattern.lift _ _ Code).
 - change (Store.acc 8366%num (lane_store v) = C.fit (Fuint 7) (Store.acc (output Op) issue)) in Fnc.
   rewrite (Fields Op) in Fnc. by rewrite -Fnc.
Qed.
Theorem ownership choices init start samples final x past op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start samples final (x::past) ->
 opcode (instruction (Store.acc 76023%num x)) = literal32 op ->
 Store.acc 8366%num x <> zeros 7 ->
 exists stalls issue tail f pkt p,
 past=cat stalls (issue::tail) /\
 List.Forall (fun z=>is_zero (Store.acc 8924%num z) = true) stalls /\
 RFCSRIssue.issued past=Some issue /\
 RFCSRPush.issued f past=Some (pkt,p) /\
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f /\
 pattern op (Store.acc (word p) pkt) /\ C.fit (Fuint 7) (decoded Op p pkt) <> zeros 7.
Proof.
 move=> Init Log Code NZ.
 have [prefix [prev [sample [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst x.
 have Live:held Inst (lane_store v) <> zeros 64.
 { have I:Store.acc 76023%num (lane_store v)=C.fit (Fuint 64) (held Inst (lane_store v)) :=
      path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ EventPortSignals.EventPortSignals.dut.
   move=> Z. rewrite I Z in Code. destruct op;vm_compute in Code;discriminate. }
 have [_ [issue [_ [f [pkt [p [_ [Issued [Push Pos]]]]]]]]]:=
   CSRPortLoggedIssue.CSRPortLoggedIssue.origin _ _ _ _ _ _ Init Tail _ _ _ v Live.
 have [stalls [rest [Split Quiet]]]:=latest _ _ Issued.
 exists stalls,issue,rest,f,pkt,p.
 exact (conj Split (conj Quiet (conj Issued (conj Push (conj Pos
   (project v _ _ _ _ _ _ _ _ Tail Issued Push Pos Code NZ)))))).
Qed.
Print Assumptions ownership.
End CSRPortLoggedPacket.
