From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import CSRPortOpcode CSRPortPattern CSRPortQueueRead CSRPortQueuePush CSRPortQueueOrigin
 CSRPortIssueRegisters CSRPortIssueCapture CSRPortIssueOrigin CSRPortDecoderOverride CSRPortDecoderFault CSRPortDecoderPaths
 DUTAdd64Cone.
From NutFixed Require Import RFPortJointNoALegal RFPortJointNoAQueue RFPortJointNoAIssue CSRPortQueueDecode CSRPortNoAtom.
Module RFJointNoATrace.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortQueueDecode.CSRPortQueueDecode LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem source choices inputs start xs rest previous phase sample states
 (u:edge_view choices phase previous sample states) :
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 samples inputs = cat xs rest -> ProtocolRun.execute choices start xs previous ->
 Store.acc 8367%num (lane_store u) = from_nat 3 1 ->
 nth false (Store.acc 8366%num (lane_store u)) 5 = false.
Proof.
 move=> Init Along Whole Trace U.
 case: (boolP (held Func (lane_store u) == zeros 7)) => [/eqP Zero|/eqP NZ].
 - change (nth false (held Func (lane_store u)) 5 = false). by rewrite Zero.
 have [issue [[prefix [sample0 [suffix [before [after [v [List [Run [Eval [En At]]]]]]]]]] Saved]] :=
   RFJointNoAIssue.origin choices _ start xs Init _ _ _ _ u Trace NZ.
 have Nop:Store.acc 8936%num issue <> zeros 7.
 { move=> Z. apply NZ. rewrite (Saved Func).
   change (C.fit (Fuint 7) (Store.acc 8936%num issue) = zeros 7). by rewrite Z. }
 rewrite At in Nop.
 have [slot [p [packet [Pos [Push Fields]]]]] :=
   RFJointNoAQueue.provenance _ _ _ prefix Init _ _ _ _ v Run Nop.
 rewrite -At in Pos Fields.
 have Origin:from_queue choices start xs issue packet p.
 { exists prefix,sample0,suffix,before,after,v,slot.
   exact (conj List (conj Run (conj Eval (conj En (conj At (conj Pos Push)))))). }
 have [_ Legal] := RFJointNoALegal.legal _ _ _ _ _ _ _ _ Init Along Whole Origin.
 have [ph [q [st [te [Snap Eq]]]]] := source_snapshot _ _ _ _ _ _ Origin.
 subst packet.
 change (held Unit (lane_store u) = from_nat 3 1) in U.
 rewrite (Saved Unit) in U.
 change (C.fit (Fuint 3) (Store.acc (output FunctionalUnit) issue) = from_nat 3 1) in U.
 rewrite (Fields FunctionalUnit) in U.
 change (nth false (held Func (lane_store u)) 5 = false).
 rewrite (Saved Func).
 change (nth false (C.fit (Fuint 7) (Store.acc (output Op) issue)) 5 = false).
 rewrite (Fields Op). exact (CSRPortNoAtom.CSRPortNoAtom.safe Snap p Legal U).
Qed.
Print Assumptions source.
End RFJointNoATrace.
