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
From NutFixed Require Import CSRPortIssueRegisters CSRPortIssueCapture CSRPortOwnedOperation CSRPortQueueDecode CSRPortDecoderPaths CSRPortDecoderFault.
Module CSRPortSelectedOrigin.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortTransaction.CSRPortTransaction CSRPortQueueDecode.CSRPortQueueDecode.
(* The fault condition refers to the instruction that supplied the held
   operation, not to every packet accepted by the frontend. *)
Definition clear_owner choices start path x f :=
 forall (xs:seq C.sample) i0 i1 i2 issue packet p,
 path=rcons (rcons (rcons xs i0) i1) i2 ->
 CSRPortIssueOrigin.CSRPortIssueOrigin.captured choices start xs issue ->
 (forall b, held b x = fresh b issue) ->
 from_queue choices start xs issue packet p ->
 pattern f (Store.acc (CSRPortDecoderPaths.CSRPortDecoderPaths.word p) packet) ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear p packet.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem operation {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) f init start (xs:seq C.sample) :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 CSRPortIssueOrigin.CSRPortIssueOrigin.execute choices start xs = Some older ->
 R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 fetched f (lane_store u) ->
 clear_owner choices start (rcons (rcons (rcons xs i0) i1) i2) (lane_store v) f ->
 Store.acc 8366%num (lane_store v) <> zeros 7.
Proof.
 move=> Init Trace EX WB Fetch Clear.
 have [issue [Past [Saved [Code _]]]]:=CSRPortOwnedOperation.CSRPortOwnedOperation.owned
    v w u f init start xs Init Trace EX WB Fetch.
 have [packet [p [Origin [_ [Pattern [_ Continue]]]]]]:=decode _ _ _ _ _ _ Init Past Code.
 have [_ Op]:=Continue (Clear xs i0 i1 i2 issue packet p Logic.eq_refl Past Saved Origin Pattern).
 have Fnc:Store.acc 8366%num (lane_store v)=from_nat 7 (f3 f) := Logic.eq_trans (Saved Func) Op.
 rewrite Fnc. destruct f;vm_compute;discriminate.
Qed.
Print Assumptions operation.
End CSRPortSelectedOrigin.
