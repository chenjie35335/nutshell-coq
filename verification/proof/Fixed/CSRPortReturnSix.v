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
From NutFixed Require Import CSRPortQueueDecode CSRPortOwnedOperation CSRPortQueuePush CSRPortQueueRead
 CSRPortDecoderPaths CSRPortDecoderOverride CSRPortDecoderFault CSRPortOpcode CSRPortTransaction
 CSRPortIssueOrigin CSRPortIssueRegisters CSRPortIssueCapture CSRPortReferenceAddress DUTAdd64Cone.
From NutFixed Require Import CSRPortNonzero CSRPortThreeView.
Module CSRPortReturnSix.
Import CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderFault.CSRPortDecoderFault
 CSRPortQueueDecode.CSRPortQueueDecode CSRPortOwnedOperation.CSRPortOwnedOperation
 CSRPortTransaction.CSRPortTransaction.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Theorem operation init start xs f :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 CSRPortIssueOrigin.CSRPortIssueOrigin.execute choices start xs = Some older ->
 R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 fetched f y -> Store.acc 8366%num x <> zeros 7 ->
 Store.acc 76037%num x = from_nat 7 (f3 f).
Proof.
 move=> Init Trace EX WB Fetch.
 have [issue [Past [Saved [Code Continue]]]] := owned v w u f init start xs Init Trace EX WB Fetch.
 have [packet [p [Origin [Fields [Pattern [U Rest]]]]]] :=
   CSRPortQueueDecode.CSRPortQueueDecode.decode _ _ _ _ _ _ Init Past Code.
 move=> NZ.
 have [ph [states [st [te [Snapshot Eq]]]]]:=source_snapshot _ _ _ _ _ _ Origin.
 subst packet.
 have FromIssue:fresh Func issue = C.fit (Fuint 7) (decoded Op p (C.current_values st)).
 { change (C.fit (Fuint 7) (Store.acc (output Op) issue) =
           C.fit (Fuint 7) (decoded Op p (C.current_values st))). by rewrite Fields. }
 have Live:C.fit (Fuint 7) (decoded Op p (C.current_values st)) <> zeros 7.
 { move=> Zero. apply NZ. exact (Logic.eq_trans (Saved Func) (Logic.eq_trans FromIssue Zero)). }
 have [K Value]:=CSRPortNonzero.CSRPortNonzero.operating Snapshot p f Pattern Live.
 have Fnc:fresh Func issue = from_nat 7 (f3 f).
 { rewrite FromIssue Value. apply dut_fit_at_width. exact (size_from_nat _ _). }
 have [_ [_ Op]]:=CSRPortThreeView.CSRPortThreeView.ports (PCPortRegisters.PCPortRegisters.snap v).
 have Fn:Store.acc 8366%num x=from_nat 7 (f3 f):=Logic.eq_trans (Saved Func) Fnc.
 unfold lane_store in Fn |- *. rewrite Op Fn. apply dut_fit_at_width. exact (size_from_nat _ _).
Qed.
End Triple.
Print Assumptions operation.
End CSRPortReturnSix.
