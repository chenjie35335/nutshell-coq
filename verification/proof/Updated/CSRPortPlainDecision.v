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
From NutUpdated Require Import CSRPortPlainFrame CSRPortPlainRead CSRPortPlainEnable CSRPortPlainMatch CSRPortPlainAccess
 CSRPortImplemented CSRPortTransaction CSRPortOpcode CSRPortQueueDecode CSRPortDecoderPaths CSRPortDecoderFault.
Module CSRPortPlainDecision.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortOpcode.CSRPortOpcode CSRPortTransaction.CSRPortTransaction
 CSRPortPlainRead.CSRPortPlainRead CSRPortPlainFrame.CSRPortPlainFrame
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderFault.CSRPortDecoderFault
 CSRPortQueueDecode.CSRPortQueueDecode CSRPortPlainEnable.CSRPortPlainEnable
 CSRPortPlainMatch.CSRPortPlainMatch CSRPortPlainAccess.CSRPortPlainAccess.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition authorized x y := forall r, Store.acc 19671%num y = from_nat 12 (number r) ->
 ltB (Store.acc 76646%num x) (extract 9 8 (Store.acc 19671%num y)) = false.
Lemma member r : List.In (number r) CSRPortImplemented.CSRPortImplemented.plain.
Proof. destruct r;repeat (first [by left|right]). Qed.
Lemma regular r : ordinary (number r).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma policy {choices phase states state te} (snap:S.snapshot choices phase states state te) x f :
 let y:=C.current_values state in
 frame x y -> authorized x y -> reads f x y -> matched f x y ->
 forall r, eligible x y f (register r) (number r).
Proof.
 move=> y [Valid [Flush [Reset [Unit [Width [Len [Size [Zero Old]]]]]]]] Perm Read Match r.
 have Issue:issued x:=conj Valid (conj Flush Reset).
 apply (derive snap x f _ _ (member r) (regular r) Issue Unit Len Size Read Match).
 move=> Addr. split.
 - split;first exact Width. have Priv:=Perm r Addr. by rewrite Addr in Priv.
 - move=> Index. have Prev:=Old r (Logic.eq_trans (proj1 Match) Addr).
   have Src:=Zero Index. destruct f;cbn [zero_operand];auto.
Qed.
Definition accepted f x y :=
 matched f x y /\ size (Store.acc 19671%num y) = 12 /\
 forall r, eligible x y f (register r) (number r).
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Theorem decision inputs result init start xs f :
 generated_lo_run choices inputs = Some result ->
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 CSRPortIssueOrigin.CSRPortIssueOrigin.execute choices start xs = Some older ->
 size xs < R.input_count inputs -> i0 = ResetExecution.ResetExecution.P.cycle_sample inputs (size xs) ->
 R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 fetched f y ->
 exists issue packet p,
   from_queue choices start xs issue packet p /\
   pattern f (Store.acc (word p) packet) /\
   (clear p packet -> authorized x y -> reads f x y -> accepted f x y).
Proof.
 move=> Run Init Trace Bound Sample EX Mid WB Fetch.
 have [Frame [issue [packet [p [Origin [Pattern Continue]]]]]] :=
   evidence v w u inputs result init start xs f Run Init Trace Bound Sample EX Mid WB Fetch.
 exists issue,packet,p. split;first exact Origin. split;first exact Pattern.
 move=> Clean Priv Read. have Match:=Continue Clean Read.
 split;first exact Match. split.
 - by case:Frame=> [_ [_ [_ [_ [_ [Len _]]]]]].
 - exact (policy (PCPortRegisters.PCPortRegisters.snap u) x f Frame Priv Read Match).
Qed.
End Triple.
Print Assumptions decision.
End CSRPortPlainDecision.
