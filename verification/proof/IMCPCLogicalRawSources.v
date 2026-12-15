From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCActualCausalRoutes IMCPCActualNormalLiveStep IMCPCConcreteCausalLedger IMCPCJointInvariantDraft.

Module IMCPCLogicalRawSources.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Theorem pending_sources choices initial whole current expected cursor cause:
 IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole current expected cursor cause ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_sources choices initial whole cause.
Proof.
 move=>[parent[first[e[a[causes[Route[Quiet[Member Rest]]]]]]]].
 exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route_sources choices initial whole parent first e a causes Route cause Member).
Qed.
Theorem actual_logical_sources choices initial whole before owners cells debts:
 (forall c,List.In c cells ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole before owners c) ->
 (forall cause,List.In cause debts ->exists expected cursor,
   IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole before expected cursor cause) ->
 forall c,List.In c(IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical choices before cells debts) ->
 forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_sources choices initial whole cause.
Proof.
 move=>Bindings Pending c Member cause InCause.
 rewrite/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical in Member.
 apply List.in_app_or in Member as[Old|Fresh].
 - have InOld:=IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.drop_member _ (IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count choices before)cells c Old.
   have[_[_[_[_ Sources]]]]:=Bindings c InOld.
   exact(Sources cause InCause).
 - case Valid:(is_zero(Store.acc 47215%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)))in Fresh;first contradiction.
   destruct Fresh as[Same|Empty];last contradiction. subst c.
   change(List.In cause debts)in InCause.
   have[expected[cursor Actual]]:=Pending cause InCause.
   exact(pending_sources choices initial whole before expected cursor cause Actual).
Qed.
End IMCPCLogicalRawSources.
