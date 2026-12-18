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
From NutUpdated Require Import CSRPortQueuePacket CSRPortQueueDecode CSRPortDecoderFault
 CSRPortDecoderPaths CSRPortIssueOrigin CSRPortOpcode CSRPortOwnedOperation CSRPortTransaction
 CSRPortZeroHistory CSRPortZeroRead CSRPortCommitReady CSRPortPrivilege CSRPortPlainRead DUTAdd64Cone.
Module CSRPortPlainFrame.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortOpcode.CSRPortOpcode CSRPortTransaction.CSRPortTransaction
 CSRPortPlainRead.CSRPortPlainRead CSRPortQueueDecode.CSRPortQueueDecode
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderFault.CSRPortDecoderFault.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition frame x y :=
 Store.acc 8409%num x = [::true] /\ Store.acc 8351%num x = [::false] /\ Store.acc 76030%num x = [::false] /\
 Store.acc 8367%num x = from_nat 3 3 /\ size (Store.acc 76646%num x) = 2 /\
 size (Store.acc 19671%num y) = 12 /\ size (Store.acc 26367%num y) = 5 /\
 (Store.acc 26367%num y = zeros 5 -> Store.acc 30773%num y = zeros 64) /\
 (forall r, Store.acc 78886%num x = from_nat 12 (number r) ->
    Store.acc 76932%num x = CSRPortData.CSRPortData.read x (register r)).
Lemma positive choices start xs issue packet p :
 from_queue choices start xs issue packet p -> 0 < size xs.
Proof.
 move=> [pre [sample [suffix [before [after [v [slot [Eq _]]]]]]]].
 rewrite Eq. by destruct pre.
Qed.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Theorem evidence inputs result init start xs f :
 generated_lo_run choices inputs = Some result ->
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 CSRPortIssueOrigin.CSRPortIssueOrigin.execute choices start xs = Some older ->
 size xs < R.input_count inputs -> i0 = ResetExecution.ResetExecution.P.cycle_sample inputs (size xs) ->
 R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 fetched f y ->
 frame x y /\ exists issue packet p,
   from_queue choices start xs issue packet p /\
   pattern f (Store.acc (word p) packet) /\
   (clear p packet -> reads f x y -> matched f x y).
Proof.
 move=> Run Init Trace Bound Sample EX Mid WB Fetch.
 have [issue [packet [p [Origin [Pattern [Unit Rest]]]]]] :=
   CSRPortQueuePacket.CSRPortQueuePacket.operation v w u f init start xs Init Trace EX WB Fetch.
 split; last (exists issue,packet,p; exact (conj Origin (conj Pattern Rest))).
 have Pos:=positive _ _ _ _ _ _ Origin.
 have Low:C.lookup 2%num i0 = Some [::false].
 { rewrite Sample (ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Bound).
   by rewrite (negbTE (lt0n_neq0 Pos)). }
 have [Valid [Flush Reset]]:=CSRPortCommitReady.CSRPortCommitReady.ready v w u EX Low (proj1 Fetch).
 have P:=CSRPortPrivilege.CSRPortPrivilege.width_at _ _ _ xs Init _ _ _ _ v Trace.
 have [Eq [Addr [Imm _]]]:=align v w u f (CSRPortOwnedOperation.CSRPortOwnedOperation.operands u WB) Fetch.
 have Len:size (Store.acc 19671%num y) = 12 by rewrite Addr /A.address size_extract.
 have Size:size (Store.acc 26367%num y) = 5 by rewrite Imm /CSRPortDecode.CSRPortDecode.immediate dut_fit_uint_low size_low.
 have Early:=CSRPortZeroHistory.CSRPortZeroHistory.prefix _ _ _ xs Init _ Trace.
 have Next:=CSRPortZeroHistory.CSRPortZeroHistory.preserve _ _ _ _ _ Early EX.
 have Ended:=CSRPortZeroHistory.CSRPortZeroHistory.preserve _ _ _ _ _ Next Mid.
 have X0:=CSRPortZeroHistory.CSRPortZeroHistory.current u Ended WB.
 have Zero:=CSRPortZeroRead.CSRPortZeroRead.zero (PCPortRegisters.PCPortRegisters.snap u) X0.
 have Old:=CSRPortPlainRead.CSRPortPlainRead.old (PCPortRegisters.PCPortRegisters.snap v).
 exact (conj Valid (conj Flush (conj Reset (conj Unit (conj P (conj Len (conj Size (conj Zero Old)))))))).
Qed.
End Triple.
Print Assumptions evidence.
End CSRPortPlainFrame.
