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
Module CSRPortEventFunction.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem function_code choices init start samples final x past op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start samples final (x::past) ->
 opcode (instruction (Store.acc 76035%num x)) = literal32 op ->
 CSRPortEventClear.CSRPortEventClear.pass (CSRPortEventTrace.CSRPortEventTrace.origin past) ->
 Store.acc 8366%num x=from_nat 7 (f3 op).
Proof.
 move=> Init Log Code Pass.
 have [prefix [prev [sample [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst x.
 have Live:held Inst (lane_store v) <> zeros 64.
 { have I:Store.acc 76035%num (lane_store v)=C.fit (Fuint 64) (held Inst (lane_store v)) :=
      path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ EventPortSignals.EventPortSignals.dut.
   move=> Z. rewrite I Z in Code. destruct op;vm_compute in Code;discriminate. }
 have [_ [issue [_ [f [pkt [p [_ [Issued [Push Pos]]]]]]]]]:=
   CSRPortLoggedIssue.CSRPortLoggedIssue.origin _ _ _ _ _ _ Init Tail _ _ _ v Live.
 unfold CSRPortEventTrace.CSRPortEventTrace.origin in Pass.
 rewrite Issued (CSRPortEventTrace.CSRPortEventTrace.positioned _ _ Pos) Push in Pass.
 have Fields:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Pos _ _ Tail.
 have [Ex _]:=IssuePorts.ports _ _ _ _ _ _ _ _ _ v Tail Issued.
 have Fnc:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Tail Func.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
    (RFCSRInstruction.issued _ _ _ _ Push) _ _ Tail.
 subst pkt.
 have I:Store.acc 76035%num (lane_store v) = C.fit (Fuint 64) (Store.acc (output Instruction) issue) := Ex.
 rewrite I (Fields Instruction) (word_value Snap) fitted_twice in Code.
 have Pattern:=CSRPortPattern.CSRPortPattern.lift _ _ Code.
 have [_ Decode]:=CSRPortDecoderOverride.CSRPortDecoderOverride.overrides Snap p op Pattern.
 have Clear:=CSRPortEventClear.CSRPortEventClear.clear Snap p Pass.
 have [_ OpCode]:=Decode (CSRPortDecoderFault.CSRPortDecoderFault.normal Snap p Clear).
 change (Store.acc 8366%num (lane_store v) = C.fit (Fuint 7) (Store.acc (output Op) issue)) in Fnc.
 rewrite Fnc (Fields Op) OpCode. apply dut_fit_at_width. apply size_from_nat.
Qed.
Print Assumptions function_code.
End CSRPortEventFunction.
