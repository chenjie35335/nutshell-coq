From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMStrictCheckerOwnerWindow IMStrictLinkedCheckerWindow FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionEventDelay.
Module IMCExceptionOrdinaryLink.
Import ActualRegisterLane.ActualRegisterLane EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.
Import EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc.

(* Only the current writeback receipt is on the ordinary branch.
   The reference part is a property of this checker edge alone. *)
Definition ordinary choices initial whole (before after:point choices) :=
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\
 ~~is_zero (Store.acc 41924%num (lane_store (actual choices before)))=false /\
 (is_zero (Store.acc 8902%num (lane_store (actual choices after)))=true ->
  is_zero (Store.acc 9772%num (lane_store (actual choices after)))=false ->
  is_zero (Store.acc 14810%num (lane_store (actual choices after)))=true).

Theorem recover choices initial whole ex before after owner :
 ordinary choices initial whole before after ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 checker_token (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\
 is_zero (Store.acc 42680%num (lane_store (actual choices ex)))=true.
Proof.
 move=>[Legal [Quiet _]] First Link Slot. split;first exact Legal.
 rewrite (checker_tokens _ _ _ _ _ Link) (wb_tokens _ _ _ _ _ First) in Slot.
 case WB:(is_zero (Store.acc 7922%num (lane_store (actual choices before)))) in Slot;last discriminate Slot.
 have Clear:is_zero (Store.acc 1297%num (lane_store (actual choices ex)))=true.
 { case Core:(is_zero (Store.acc 1297%num (lane_store (actual choices ex)))) in Slot |- *;first reflexivity.
   discriminate Slot. }
 have [middle [Same _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view
   choices initial whole ex before First.
 rewrite -Same in Quiet.
 exact(proj1 (IMCExceptionEventDelay.IMCExceptionEventDelay.wb_normal (actual choices ex) middle Clear Quiet)).
Qed.
Print Assumptions recover.
End IMCExceptionOrdinaryLink.
