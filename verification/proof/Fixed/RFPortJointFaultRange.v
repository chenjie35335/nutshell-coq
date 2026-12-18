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
Module RFJointFaultRange.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=LoRunPrefixSamples.LoRunPrefixSamples.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
(* Only the two possible sources of a stale fault are left here.
   A walk requires a returned PTE. A held hit requires a blocked
   output and an EX slot which is waiting before and after the edge. *)
Definition risk (x y:Store.t):=
 (Store.acc 80458%num x<>[::true;false] /\ is_zero (Store.acc 5059%num x)=false /\
 RFJointWalkBranch.returned x=true /\
 (Store.acc 80458%num y=[::false;true] \/
 (Store.acc 80458%num y=zeros 2 /\ Store.acc 80157%num y=[::false] /\
    Store.acc 80162%num y=[::true] /\ Store.acc 80196%num y=[::true]))) \/
 (Store.acc 80458%num x=[::false;true] /\ Store.acc 80458%num y=[::false;true] /\
  Store.acc 3566%num x=[::true] /\ Store.acc 3542%num x=[::true] /\
  Store.acc 4936%num x=[::true] /\ Store.acc 3700%num x<>[::true]).
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Definition window:=
 forall xs rest prev i states
   (w:edge_view choices (F.Cycle (size xs)) prev i states),
 P.samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev i false=Some states ->
 RFJointBusyOrigin.pending (C.next_registers (view_state w)) ->
 forall prefix j before (v:edge_view choices (F.Cycle (size prefix)) before j prev),
 xs=rcons prefix j -> ProtocolRun.execute choices start prefix before ->
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] before j false=Some prev ->
 ~risk (lane_store v) (lane_store w).
Theorem refined: window -> RFJointFaultPolicy.window choices inputs start.
Proof.
 move=> Rules xs rest prev i states w Split Exec Eval Busy prefix j before v Eq Earlier Prev.
 move=> [[Other Cause] [Overlap Status]]. destruct Overlap as [Miss|[Valid [Mark Stuck]]].
 - have [Empty _]:=Miss. have Z:=RFJointFaultNoHit.absent v Empty.
   case:Cause=>[Hit|[Wait Bad]].
   + by rewrite Z in Hit.
   + apply (Rules _ _ _ _ _ w Split Exec Eval Busy _ _ _ v Eq Earlier Prev). left.
     exact (conj Other (conj Wait (conj Bad Status))).
 - apply (Rules _ _ _ _ _ w Split Exec Eval Busy _ _ _ v Eq Earlier Prev).
   case:Cause=>[Hit|[Wait Bad]];last exact (or_introl (conj Other (conj Wait (conj Bad Status)))).
   have Full:P.samples inputs=prefix++j::i::rest by rewrite Split Eq -cats1 -catA.
   have Active:=RFJointExitProtocol.contract choices inputs start Init Along.
   have [old [Root Inv]]:=RFJointExitRun.history choices _ start Init inputs Active prefix _ before Full Earlier.
   have Cur:=RFJointExitRun.current choices _ _ _ _ v old Root Inv.
   have [From _]:=Active prefix (i::rest) _ _ _ v Full Earlier Prev.
   have Warm:is_zero (Store.acc 1297%num (lane_store v))=true.
   { case:Status=>[Held|[Zero _]].
     - have Pending:RFJointBusyOrigin.pending (C.next_registers (view_state v)).
       { unfold RFJointBusyOrigin.pending.
         rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in Held.
         rewrite Held. discriminate. }
       exact (proj1 (RFJointBusyOrigin.origin choices _ start prefix _ _ _ _ v Init Earlier Pending)).
     - have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) prev i states w Init Along Split Exec.
       have New:RFJointBusyOrigin.pending (lane_store w)->RFJointClearStep.resident (lane_store w).
       { move=> Bad. exfalso. exact (Bad Zero). }
       have Second:=RFJointClearStep.source w _ _ _ Init Exec Busy New Idle.
       exact (proj1 (RFJointHazardClean.clean v w (proj1 (RFJointFaultYoung.valid w Second)))). }
   have [Lead Tail]:=RFJointFaultMark.next choices _ start prefix _ _ _ _ _ _ _ v w Init Earlier Cur From Mark Warm.
   right. exact (conj Lead (conj Tail (conj Valid (conj Mark (conj Hit Stuck))))).
Qed.
Theorem normal:window -> RFJointClearHistory.page_ok choices inputs start.
Proof. move=> H. exact (RFJointFaultPolicy.normal choices inputs start Init Along (refined H)). Qed.
End Prefix.
Print Assumptions normal.
End RFJointFaultRange.
