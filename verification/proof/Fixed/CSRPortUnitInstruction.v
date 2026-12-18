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
From NutFixed Require Import CSRPortOpcode CSRPortPattern CSRPortQueueRead CSRPortQueuePush CSRPortQueueOrigin
 CSRPortIssueRegisters CSRPortIssueCapture CSRPortIssueOrigin CSRPortDecoderOverride CSRPortDecoderFault CSRPortDecoderPaths
 DUTAdd64Cone.
From NutFixed Require Import CSRPortUnitOrigin CSRPortInverseOverride CSRPortInverse CSRPortCandidate CSRPortQueueDecode.
From NutFixed Require Import EventPortSignals EventPortDelay.
Module CSRPortUnitInstruction.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortQueueDecode.CSRPortQueueDecode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem owner choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 forall phase prev sample states (v:edge_view choices phase prev sample states),
 CSRPortUnitIssue.execute choices start xs = Some prev ->
 is_zero (CSRPortCandidate.CSRPortCandidate.candidate (lane_store v)) = false ->
 exists issue packet p, from_queue choices start xs issue packet p /\
 CSRPortInverse.CSRPortInverse.decoded (Store.acc (word p) packet) /\
 Store.acc 76035%num (lane_store v) = C.fit (Fuint 64) (Store.acc (word p) packet).
Proof.
 move=> Init phase prev sample states v Trace Hit.
 have SnapV:=PCPortRegisters.PCPortRegisters.snap v.
 have [U [_ [_ NZ]]]:=CSRPortCandidate.CSRPortCandidate.decode SnapV Hit.
 have Live:held Unit (lane_store v) <> zeros 3.
 { change (Store.acc 8367%num (C.current_values (view_state v)) <> zeros 3).
   rewrite U. discriminate. }
 have [issue [Past Saved]]:=CSRPortUnitIssue.origin _ _ _ xs Init _ _ _ _ v Trace Live.
 have Link:Store.acc 76035%num (lane_store v) = C.fit (Fuint 64) (held Inst (lane_store v)) :=
   path_value SnapV _ _ _ _ EventPortSignals.EventPortSignals.dut.
 have Ins:Store.acc 76035%num (lane_store v) = fresh Inst issue.
 { rewrite Link (Saved Inst). unfold fresh. cbn [CSRPortIssueRegisters.CSRPortIssueRegisters.width]. apply fitted_twice. }
 have UnitIssue:fresh Unit issue = from_nat 3 3 := Logic.eq_trans (Logic.eq_sym (Saved Unit)) U.
 have F:fresh Func issue <> zeros 7 by move=> Z;apply NZ;exact (Logic.eq_trans (Saved Func) Z).
 destruct Past as [prefix [x [suffix [before [after [u [List [Run [Eval [En At]]]]]]]]]].
 have N: Store.acc 8937%num issue <> zeros 3.
 { change (C.fit (Fuint 3) (Store.acc 8937%num issue) = from_nat 3 3) in UnitIssue.
   move=> Z. rewrite Z in UnitIssue. discriminate. }
 rewrite At in N.
 have [slot [p [packet [Pos [Push Fields]]]]]:=
    CSRPortUnitOrigin.provenance _ _ _ prefix Init _ _ _ _ u Run N.
 rewrite -At in Pos Fields.
 have Origin:from_queue choices start xs issue packet p.
 { exists prefix,x,suffix,before,after,u,slot.
   exact (conj List (conj Run (conj Eval (conj En (conj At (conj Pos Push)))))). }
 exists issue,packet,p. split; first exact Origin.
 have [ph [sts [st [te [Snap Eq]]]]]:=source_snapshot _ _ _ _ _ _ Origin.
 subst packet.
 change (C.fit (Fuint 3) (Store.acc (output FunctionalUnit) issue) = from_nat 3 3) in UnitIssue.
 change (C.fit (Fuint 7) (Store.acc (output Op) issue) <> zeros 7) in F.
 rewrite (Fields FunctionalUnit) in UnitIssue. rewrite (Fields Op) in F. split; first exact (CSRPortInverseOverride.CSRPortInverseOverride.classified Snap p UnitIssue F).
 rewrite Ins.
 change (C.fit (Fuint 64) (Store.acc (output Instruction) issue) = C.fit (Fuint 64) (Store.acc (word p) (C.current_values st))).
 rewrite Fields (word_value Snap). exact (fitted_twice _ _).
Qed.
Print Assumptions owner.
End CSRPortUnitInstruction.
