From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution PCPortRegisters
 RFPortJointBusyOrigin RFPortJointTokenBoundary RFPortJointTokenFirst RFPortJointClearHistory
 RFPortJointTokenOutput RFPortJointTokenPriorFault.
From NutFixed Require Import RFPortJointWalkOwner RFPortJointFaultBack RFPortJointFaultYoung RFPortJointClearStep
 RFPortJointNoA LSUIdleHistory RFPortJointTokenTranslated RFPortJointFaultRisk.
From NutFixed Require Import RFPortJointFaultPolicy RFPortJointExitRun RFPortJointExitProtocol RFPortJointFaultMark
 RFPortJointWalkBranch RFPortJointFaultNoHit RFPortJointHazardClean LSUResponseRegister.
From NutFixed Require Import RFPortJointTokenHistory RFPortJointWalkMark CSRPortPCFIFO CSRPortIFUWalkYoung.
Module CSRPortIFUWalkBusy.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Section Prefix.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (inputs:seq (VarOrder.T*seq bits))
 (start:LoCircuit.LoCircuit.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Theorem delayed prefix rest before j prev phase sample final
 (v:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle (size prefix)) before j prev)
 (w:edge_view choices phase prev sample final):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=prefix++j::rest ->
 ProtocolRun.execute choices start prefix before ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] before j false=Some prev ->
 is_zero (Store.acc 8409%num (lane_store w))=false -> CSRPortPCFIFO.CSRPortPCFIFO.clear (lane_store w)=false ->
 Store.acc 80464%num (lane_store w)=[::false] \/ RFJointBusyOrigin.pending (lane_store w).
Proof.
 move=> Full Earlier Prev Live Clean.
 have [Low|Cause]:=RFJointFaultRisk.source v w;first exact (or_introl Low).
 right.
 have Active:=RFJointExitProtocol.contract choices inputs start Init Along.
 have Translation: Store.acc 80458%num (lane_store v)=[::true;false] -> RFJointBusyOrigin.pending (lane_store w).
 { move=> One.
   have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start prefix (j::rest) before j prev v Init Along Full Earlier.
   have [_ [_ SC]]:=RFJointNoA.actual choices inputs start prefix (j::rest) before j prev v Init Along Full Earlier.
   have First:=RFJointWalkOwner.seen choices inputs start Init Along prefix (j::rest) _ _ _ _ v Full Earlier Idle One.
   have [Warm PF]:=CSRPortIFUWalkYoung.CSRPortIFUWalkYoung.blocked v w First Live Clean Idle SC.
   exact (RFJointFaultBack.next choices _ start prefix _ _ _ _ _ _ _ v w Init Earlier One Warm PF). }
 destruct Cause as [Hit|[Wait _]].
 - have [old [Root Prev0]]:=RFJointTokenHistory.history choices _ start Init prefix before Earlier.
   have [a [b [A [B L]]]]:=RFJointTokenHistory.current choices _ _ _ _ v old Root Prev0.
   destruct a;last by rewrite (RFJointFaultNoHit.absent v A) in Hit.
   destruct b;last exact (Translation (L Logic.eq_refl Logic.eq_refl)).
   have [prior [At Inv]]:=RFJointExitRun.history choices _ start Init inputs Active prefix _ before Full Earlier.
   have Cur:=RFJointExitRun.current choices _ _ _ _ v prior At Inv.
   have [From _]:=Active prefix rest _ _ _ v Full Earlier Prev.
   have [Warm _]:=RFJointHazardClean.clean v w (CSRPortIFUWalkYoung.CSRPortIFUWalkYoung.valid w Live).
   have [_ Held]:=RFJointFaultMark.next choices _ start prefix _ _ _ _ _ _ _ v w Init Earlier Cur From B Warm.
   unfold RFJointBusyOrigin.pending. rewrite Held. discriminate.
 - apply Translation. exact (RFJointWalkMark.waiting choices inputs start Init Along Active prefix _ _ _ _ _ v Full Earlier Wait).
Qed.
End Prefix.
Print Assumptions delayed.
End CSRPortIFUWalkBusy.
