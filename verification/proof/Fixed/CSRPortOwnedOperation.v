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
From NutFixed Require Import CSRPortTransaction CSRPortIssueOrigin CSRPortOpcode CSRPortLocal DUTAdd64Cone.
From NutFixed Require Import EventPortSignals EventPortDelay.
Module CSRPortOwnedOperation.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode CSRPortTransaction.CSRPortTransaction.
Import CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture.
Definition decode_issue f issue :=
 fresh Right issue = sext 52 (CSRPortReferenceAddress.CSRPortReferenceAddress.address (instruction (fresh Inst issue))) /\
 fresh Func issue = from_nat 7 (f3 f).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma operands {choices phase prev sample states}
 (v:edge_view choices phase prev sample states) :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] prev sample false = Some states ->
 CSRPortALU.CSRPortALU.operands (lane_store v).
Proof.
 move=> E. have OK := CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ E.
 rewrite /CSRPortLocal.CSRPortLocal.good (view_root v) in OK. exact (proj1 OK).
Qed.
Lemma not_empty f : opcode (instruction (C.fit (Fuint 64) (zeros 64))) <> literal32 f.
Proof. destruct f; vm_compute; discriminate. Qed.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation ex := (lane_store v).
Local Notation obs := (lane_store u).
Theorem owned f init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 CSRPortIssueOrigin.CSRPortIssueOrigin.execute choices start xs = Some older ->
 R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 fetched f obs ->
 exists issue,
  CSRPortIssueOrigin.CSRPortIssueOrigin.captured choices start xs issue /\
  (forall b, held b ex = fresh b issue) /\
  opcode (instruction (fresh Inst issue)) = literal32 f /\
  (decode_issue f issue -> reads f ex obs -> matched f ex obs).
Proof.
 move=> Init Prefix EX WB Fetched.
 have X := operands v EX. have Y := operands u WB.
 have [Eq _] := align v w u f Y Fetched.
 have Code := proj2 Fetched. rewrite Eq in Code.
 have Link : Store.acc 76035%num ex = C.fit (Fuint 64) (held Inst ex) :=
   path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ EventPortSignals.EventPortSignals.dut.
 have Nonempty : held Inst ex <> zeros 64.
 { move=> Z. rewrite Link Z in Code. exact (not_empty f Code). }
 have [issue [Past Saved]] := CSRPortIssueOrigin.CSRPortIssueOrigin.origin choices init start xs Init _ _ _ _ v Prefix Nonempty.
 have Word : Store.acc 76035%num ex = fresh Inst issue.
 { rewrite Link (Saved Inst). unfold fresh. cbn [CSRPortIssueRegisters.CSRPortIssueRegisters.width]. apply fitted_twice. }
 exists issue. split; first exact Past. split; first exact Saved. split; first by rewrite -Word.
 move=> [RightArg FuncCode] Data. refine (transaction v w u f X Y Fetched _ Data).
 unfold packet. rewrite Word. exact (conj (Logic.eq_trans (Saved Right) RightArg) (Logic.eq_trans (Saved Func) FuncCode)).
Qed.
End Triple.
Print Assumptions owned.
End CSRPortOwnedOperation.
