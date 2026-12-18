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
From NutFixed Require Import PCPortQueue CSRPortQueueCursor CSRPortEventPacket.
From NutFixed Require Import CSRPortPCOverrideClean CSRPortPCPatternCodec.
Module CSRPortPCOverride.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem clean choices start xs final x past:
 RFObservation.logged choices start xs final (x::past) ->Store.acc 8367%num x<>from_nat 3 3 ->
 CSRPortPCPatternCodec.CSRPortPCPatternCodec.clean past.
Proof.
 move=> Log UnitOK issue f pkt Issued Push Pos.
 have [prefix [prev [sample [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst x.
 have Fields:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Pos _ _ Tail.
 have Fnc:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Tail Unit.
 change (Store.acc 8367%num (lane_store v)=C.fit (Fuint 3) (Store.acc (output FunctionalUnit) issue)) in Fnc.
 rewrite Fnc (Fields FunctionalUnit) in UnitOK.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
    (RFCSRInstruction.issued _ _ _ _ Push) _ _ Tail.
 subst pkt. exact (CSRPortPCOverrideClean.CSRPortPCOverrideClean.ordinary Snap true UnitOK).
Qed.
Print Assumptions clean.
End CSRPortPCOverride.
