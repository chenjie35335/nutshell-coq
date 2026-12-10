From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaLagNextRelation MisaLagBubbleStep MisaLagHoldStep MisaImmediateLagStep MisaImmediateNoneLagStep MisaImmediateOwnerFromJoint MisaSameOwnerImmediateUpdates MisaReferenceOwnerLedger MisaReferenceActualChoice MisaPendingEffect EXWBCheckerTokenStep EXWBCheckerTokenHistory EXWBCheckerInstructionHistory CSRRegisterSourceKindDecode.
Module MisaImmediateEpochInvariant.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module R:=MisaLagNextRelation.MisaLagNextRelation.
Module Q:=MisaReferenceOwnerLedger.MisaReferenceOwnerLedger.
Module S:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module W:=EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.
Module E:=MscratchPendingEffect.MscratchPendingEffect.
Module X:=MisaPendingEffect.MisaPendingEffect.
Module U:=MisaSameOwnerImmediateUpdates.MisaSameOwnerImmediateUpdates.
Module F:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module J:=MisaImmediateOwnerFromJoint.MisaImmediateOwnerFromJoint.
Module L:=MisaImmediateLagStep.MisaImmediateLagStep.
(* This predicate contains only actual controls and the exact local masks.
   It never contains the cross-side old or final equality to be proved. *)
Definition compatible kind (origin current:Store.t):Prop:=
 if is_zero(Store.acc 41544%num current)then
  if Store.acc 14551%num current==from_nat 8 64 then
   L.neutral64 kind(is_zero(Store.acc 43903%num origin))(C.fit(Fuint 64)(Store.acc 41911%num origin))(zext 59(Store.acc 21679%num current))
  else J.neutral kind(is_zero(Store.acc 43903%num origin))(C.fit(Fuint 64)(Store.acc 41911%num origin))(zext 59(Store.acc 21679%num current))
 else True.
Definition covered {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (before:V.edge_view choices p0 older i0 s0)(middle:V.edge_view choices p1 s0 i1 s1)(current:V.edge_view choices p2 s1 i2 s2):Prop:=
 is_zero(Store.acc 41544%num(A.lane_store before))=false \/
 Store.acc 9772%num(A.lane_store current)=[::false] \/
 (is_zero(Store.acc 43903%num(A.lane_store before))=true /\F.choice_10205(A.lane_store current)=None) \/
 (exists kind,F.choice_10205(A.lane_store current)=Some(U.operation kind) /\compatible kind(A.lane_store before)(A.lane_store current)) \/
 (exists op,List.In op[::6;7] /\D.pattern op(Store.acc 14936%num(A.lane_store current)) /\F.choice_10205(A.lane_store current)=None).
Lemma covered_step choices k older i0 s0 i1 s1 i2 s2 tokens origin dut reference
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (current:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2):
 Q.history choices k s0 tokens origin dut reference ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 covered before middle current ->R.relation before middle ->R.relation middle current.
Proof.
 move=>History EvalMiddle EvalCurrent Covered IH.
 destruct Covered as[Reset|[Bubble|[[NoWrite NoneChoice]|[[kind[Selected Compatible]]|[op[Immediate[Pattern NoneChoice]]]]]]].
 - exact(R.actual_reset_relation choices _ _ _ _ _ _ _ _ _ _ before middle current Reset).
 - exact(MisaLagBubbleStep.MisaLagBubbleStep.actual_bubble_step choices _ _ _ _ _ _ _ _ _ _ before middle current IH Bubble).
 - exact(MisaLagHoldStep.MisaLagHoldStep.actual_hold_step choices _ _ _ _ _ _ _ _ _ _ before middle current IH NoWrite NoneChoice).
 - have[zimm[Width[Index Step]]]:=L.actual_immediate_step choices k older i0 s0 i1 s1 i2 s2 tokens origin dut reference before middle current kind History EvalMiddle EvalCurrent Selected IH.
   unfold compatible in Compatible. rewrite Index in Compatible. exact(proj2 Step Compatible).
 - exact(MisaImmediateNoneLagStep.MisaImmediateNoneLagStep.actual_none_step choices k older i0 s0 i1 s1 i2 s2 tokens origin dut reference before middle current op History Immediate Pattern NoneChoice IH).
Qed.
Section Execution.
Variable choices:LoFormalExpr.LoFormalExpr.invalid_choices.
(* This is an execution subset with explicit residual scope, NOT an added
   assumption for original44. Tokens and both ledgers advance on the very
   same view, and the semantic relation is proved by induction, not supplied
   as an epoch constructor premise. Initial mode0 needs no reset_seen. *)
Inductive epoch:
 forall k older i0 s0 i1 s1(tokens:S.tokens)(origin:nat->bits)(dut reference:seq E.effect),
 V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 ->
 V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1 ->Prop:=
| epoch_first:forall initial_inputs initial k i0 s0 i1 s1
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]initial i0 false=Some s0 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 epoch k initial i0 s0 i1 s1 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>[::])[::][::]before middle
| epoch_advance:forall k older i0 s0 i1 s1 i2 s2 tokens origin dut reference
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (current:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2),
 epoch k older i0 s0 i1 s1 tokens origin dut reference before middle ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 covered before middle current ->
 epoch k.+1 s0 i1 s1 i2 s2(S.advance_tokens k(A.lane_store before)tokens)(W.record_issue k(A.lane_store before)origin)
 (X.actual_effect before k(S.ex_token tokens)(S.wb_token tokens)(S.checker_token tokens)::dut)
 (Q.actual_effect before k tokens::reference)middle current.
Lemma epoch_middle_evaluated k older i0 s0 i1 s1 tokens origin dut reference before middle:
 epoch k older i0 s0 i1 s1 tokens origin dut reference before middle ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1.
Proof.
 move=>Epoch. destruct Epoch;assumption.
Qed.
Theorem epoch_history k older i0 s0 i1 s1 tokens origin dut reference before middle:
 epoch k older i0 s0 i1 s1 tokens origin dut reference before middle ->Q.history choices k s0 tokens origin dut reference.
Proof.
 move=>Epoch. induction Epoch as
 [initial_inputs initial k i0 s0 i1 s1 before middle Initialize EvalBefore EvalMiddle
 |k older i0 s0 i1 s1 i2 s2 tokens origin dut reference before middle current Epoch IH EvalCurrent Covered].
 - exact(Q.first choices initial_inputs initial k i0 s0 before Initialize EvalBefore).
 - have EvalMiddle:=epoch_middle_evaluated k older i0 s0 i1 s1 tokens origin dut reference before middle Epoch.
   exact(Q.advance choices k older i0 s0 i1 s1 tokens origin dut reference before middle IH EvalMiddle).
Qed.
Theorem epoch_semantics k older i0 s0 i1 s1 tokens origin dut reference before middle:
 epoch k older i0 s0 i1 s1 tokens origin dut reference before middle ->R.relation before middle.
Proof.
 move=>Epoch. induction Epoch as
 [initial_inputs initial k i0 s0 i1 s1 before middle Initialize EvalBefore EvalMiddle
 |k older i0 s0 i1 s1 i2 s2 tokens origin dut reference before middle current Epoch IH EvalCurrent Covered].
 - exact(R.initial_two_relation choices initial_inputs initial k i0 s0(LoFormalExpr.LoFormalExpr.Cycle k.+1)i1 s1 before middle Initialize).
 - have History:=epoch_history k older i0 s0 i1 s1 tokens origin dut reference before middle Epoch.
   have EvalMiddle:=epoch_middle_evaluated k older i0 s0 i1 s1 tokens origin dut reference before middle Epoch.
   exact(covered_step choices k older i0 s0 i1 s1 i2 s2 tokens origin dut reference before middle current History EvalMiddle EvalCurrent Covered IH).
Qed.
End Execution.
Print Assumptions epoch_history.
Print Assumptions epoch_semantics.
End MisaImmediateEpochInvariant.
