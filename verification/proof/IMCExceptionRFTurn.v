From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMCExceptionMemoryOwner IMCExceptionOrdinaryLink.
Module IMCExceptionRFTurn.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.
Import IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.
Definition turn choices initial whole before after:Prop:=
 ordinary choices initial whole before after /\
 context_at choices initial whole (cycle choices after) (lane_store (actual choices after)).
Theorem from_history choices initial whole before after :
 ordinary choices initial whole before after ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole ->
 IMCExceptionEventHistory.IMCExceptionEventHistory.prefix choices initial whole (cycle choices before) ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 turn choices initial whole before after /\ Store.acc 8462%num (lane_store (actual choices after))=[::false].
Proof.
 move=>Ordinary Startup Past Link.
 have Off:Store.acc 8462%num (lane_store (actual choices after))=[::false].
 { have Quiet:=proj1 (proj2 Ordinary).
   have [next [State _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ Link.
   have Step:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.valid_step (actual choices before) next true.
   cbn [DUTEventValidBindings.DUTEventValidBindings.reg DUTEventValidBindings.DUTEventValidBindings.source] in Step.
   rewrite -State (IMCExceptionFaultOwnerBus.IMCExceptionFaultOwnerBus.valid_bus next) Step.
   case Reset:(is_zero (Store.acc 1297%num (lane_store (actual choices before))));last reflexivity.
   move:Quiet. case:(Store.acc 41924%num (lane_store (actual choices before)))=>[|b rest];first by move=>_.
   destruct b;first by move=>Absent;discriminate Absent.
   by move=>_;destruct rest. }
 split;last exact Off. split;first exact Ordinary. split;first exact(proj1 Ordinary).
 split;first exact Startup. split;last by left.
 rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link).
 exact Past.
Qed.
End IMCExceptionRFTurn.
