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
From NutFixed Require Import CSRPortLoggedUnit CSRPortCommandInverse CSRPortCommandInverseOverride.
Module CSRPortCommandOrigin.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem classify choices init start samples final x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start samples final (x::past) ->
 Store.acc 8367%num x=from_nat 3 3 ->
 Store.acc 8366%num x=zeros 7 ->
 CSRPortEventClear.CSRPortEventClear.pass (CSRPortEventTrace.CSRPortEventTrace.origin past) ->
 exists ph st te ss p f,
 S.snapshot choices ph ss st te /\
 RFCSRPush.issued f past=Some (C.current_values st,p) /\
 CSRPortEventTrace.CSRPortEventTrace.origin past=Some (C.current_values st,p) /\
 Store.acc 76035%num x=C.fit (Fuint 64) (Store.acc (word p) (C.current_values st)) /\
 (CSRPortCommandInverse.CSRPortCommandInverse.decoded (Store.acc (word p) (C.current_values st)) \/
  Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.kind p) (C.current_values st)=zeros 4).
Proof.
 move=> Init Log Act OpZero Pass.
 have [prefix [prev [sample [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst x.
 have Live:held Unit (lane_store v) <> zeros 3.
 { change (Store.acc 8367%num (lane_store v)<>zeros 3). rewrite Act. by discriminate. }
 have [_ [issue [_ [f [pkt [p [_ [Issued [Push Pos]]]]]]]]]:=
   CSRPortLoggedUnit.CSRPortLoggedUnit.origin _ _ _ _ _ _ Init Tail _ _ _ v Live.
 have Present:CSRPortEventTrace.CSRPortEventTrace.origin past=Some (pkt,p).
 { unfold CSRPortEventTrace.CSRPortEventTrace.origin.
   by rewrite Issued (CSRPortEventTrace.CSRPortEventTrace.positioned _ _ Pos) Push. }
 rewrite Present in Pass.
 have Fields:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Pos _ _ Tail.
 have [Ex _]:=IssuePorts.ports _ _ _ _ _ _ _ _ _ v Tail Issued.
 have Fnc:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Tail Func.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
    (RFCSRInstruction.issued _ _ _ _ Push) _ _ Tail.
 subst pkt.
 have I:Store.acc 76035%num (lane_store v) = C.fit (Fuint 64) (Store.acc (output Instruction) issue) := Ex.
 rewrite (Fields Instruction) (word_value Snap) fitted_twice in I.
 have U:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Tail Unit.
 change (Store.acc 8367%num (lane_store v) = C.fit (Fuint 3) (Store.acc (output FunctionalUnit) issue)) in U.
 change (Store.acc 8366%num (lane_store v) = C.fit (Fuint 7) (Store.acc (output Op) issue)) in Fnc.
 rewrite U (Fields FunctionalUnit) in Act. rewrite Fnc (Fields Op) in OpZero.
 have Clear:=CSRPortEventClear.CSRPortEventClear.clear Snap p Pass.
 exists ph,st,te,ss,p,f.
 exact (conj Snap (conj Push (conj Present (conj I
   (CSRPortCommandInverseOverride.CSRPortCommandInverseOverride.classified Snap p Act OpZero Clear))))).
Qed.
Print Assumptions classify.
End CSRPortCommandOrigin.
