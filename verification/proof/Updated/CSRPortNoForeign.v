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
From NutUpdated Require Import CSRPortReverse CSRPortCandidate CSRPortFrontendLegal CSRPortOpcode CSRPortTransaction
 CSRPortPlainOther CSRPortPlainWalk.
Module CSRPortNoForeign.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode
 CSRPortTransaction.CSRPortTransaction CSRPortPlainOther.CSRPortPlainOther.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
(* The translated reference instruction can be forced to NOP by a fetch
   fault.  Only require translation for committed ordinary CSR operations
   whose DUT decoder did not replace the operation by a trap. *)
Definition fetch_consistent x y :=
 forall f,active y 11610%num = true -> Store.acc 8366%num x <> zeros 7 ->
 opcode (instruction (Store.acc 76023%num x)) = literal32 f ->
 is_zero (Store.acc 75718%num y) = false.
Lemma disjoint f y : fetched f y -> unrelated y -> False.
Proof.
 move=> [Live Code] [Off|Other].
 - by rewrite Live in Off.
 have Eq:=Other f. by rewrite Code onehot /same eqxx in Eq.
Qed.
Theorem inactive {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) inputs result start xs rest :
 generated_lo_run choices inputs = Some result ->
 lo_assumptions_along choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs = cat xs (i0::i1::i2::rest) ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 fetch_consistent (lane_store v) (lane_store u) ->
 unrelated (lane_store u) ->
 active (lane_store v) 76030%num = true \/
 is_zero (CSRPortCandidate.CSRPortCandidate.candidate (lane_store v)) = true.
Proof.
 move=> Run Along Init Whole Trace Mid Translation Other.
 case Clear:(active (lane_store v) 76030%num);first by left.
 right. case Hit:(is_zero (CSRPortCandidate.CSRPortCandidate.candidate (lane_store v)));first reflexivity.
 have Split:samples inputs = cat (rcons xs i0) (i1::i2::rest).
 { by rewrite Whole -cats1 -mathcomp.ssreflect.seq.catA. }
 have [Bound [Sample _]]:=CSRPortPlainWalk.CSRPortPlainWalk.timing _ _ _ _ _ _ Run Split.
 have Low:C.lookup 2%num i1 = Some [::false].
 { rewrite Sample. have L:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Bound.
   rewrite size_rcons in L |- *. exact L. }
 have [Live [Operate [issue [packet [p [Origin [_ Class]]]]]]]:=
    CSRPortReverse.CSRPortReverse.classify v w u (head (C.zero_sample lo_module_0_ports) (samples inputs)) start xs
    Init Trace Clear Mid Low Hit.
 have [_ Legal]:=CSRPortFrontendLegal.CSRPortFrontendLegal.legal _ _ _ _ _ _ _ _ Init Along Whole Origin.
 exfalso. case:Class=>[Trap|[f [Code Build]]];first exact (Legal Trap).
 exact (disjoint _ _ (Build (Translation f Live Operate Code)) Other).
Qed.
Print Assumptions inactive.
End CSRPortNoForeign.
