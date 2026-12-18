From NutFixed Require SharedCircuitAliases.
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
Module RFJointFaultPolicy.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
(* A page fault terminating translation cannot be followed by an accepted
   physical request from a younger EX entry. This follows from capture
   and redirect, independent of mode changes on the trapping edge. *)
Definition overlap (x:Store.t):=
 (Store.acc 3566%num x=[::false] /\ is_zero (Store.acc 5059%num x)=false) \/
 (Store.acc 3566%num x=[::true] /\ Store.acc 3542%num x=[::true] /\
    Store.acc 3700%num x<>[::true]).
Definition risk (x y:Store.t):=
 (Store.acc 80458%num x<>[::true;false] /\ RFJointFaultRisk.risk x) /\ overlap x /\
 (Store.acc 80458%num y=[::false;true] \/
 (Store.acc 80458%num y=zeros 2 /\ Store.acc 80157%num y=[::false] /\
    Store.acc 80162%num y=[::true] /\ Store.acc 80196%num y=[::true])).
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Definition window:=
 forall xs rest prev i states
   (w:edge_view choices (F.Cycle (size xs)) prev i states),
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs prev ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev i false=Some states ->
 RFJointBusyOrigin.pending (C.next_registers (view_state w)) ->
 forall prefix j before (v:edge_view choices (F.Cycle (size prefix)) before j prev),
 xs=rcons prefix j -> ProtocolRun.execute choices start prefix before ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] before j false=Some prev ->
 ~risk (lane_store v) (lane_store w).
Theorem normal: window -> RFJointClearHistory.page_ok choices inputs start.
Proof.
 move=> Rules xs rest prev i states w Split Exec Eval Busy.
 have [Low|[Status [prefix [j [before [v [Eq [Earlier [Prev Case]]]]]]]]]:=
   RFJointTokenBoundary.classify choices _ start xs _ _ _ _ w Init Exec Busy;first exact Low.
 case Translation:(Store.acc 80458%num (lane_store v)==[::true;false]).
 - have One:=elimT eqP Translation.
   case:Status=>[Zero|Wait]; last exact (RFJointTokenTranslated.quiet choices _ start prefix _ _ _ _ _ _ _ v w Init Earlier One Wait).
   have Full:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=prefix++j::i::rest by rewrite Split Eq -cats1 -catA.
   have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start prefix (j::i::rest) before j prev v Init Along Full Earlier.
   have [_ [_ SC]]:=RFJointNoA.actual choices inputs start prefix (j::i::rest) before j prev v Init Along Full Earlier.
   have [Idle2 _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) prev i states w Init Along Split Exec.
   have First:=RFJointWalkOwner.seen choices inputs start Init Along prefix (j::i::rest) _ _ _ _ v Full Earlier Idle One.
   have New:RFJointBusyOrigin.pending (lane_store w)->RFJointClearStep.resident (lane_store w).
   { move=> Bad. exfalso. exact (Bad Zero). }
   have Second:=RFJointClearStep.source w _ _ _ Init Exec Busy New Idle2.
   have [Warm PF]:=RFJointFaultYoung.blocked v w First Second Idle SC.
   exfalso. exact (RFJointFaultBack.next choices _ start prefix _ _ _ _ _ _ _ v w Init Earlier One Warm PF Zero).
 - have NotOne:=elimF eqP Translation.
   have [OK|Cause]:=RFJointFaultRisk.source v w;first exact OK.
   have Block:=Rules xs rest prev i states w Split Exec Eval Busy prefix j before v Eq Earlier Prev.
   have Shift:overlap (lane_store v)->Store.acc 80464%num (lane_store w)=[::false].
   { move=> Side. case:Status=>[Cold|Wait].
     - have [Ack [Sent [Off|[Clean _]]]]:=RFJointTokenFirst.capture choices _ start xs _ _ _ _ w Init Exec Cold Busy.
       + exfalso. exact (Block (conj (conj NotOne Cause) (conj Side (or_intror (conj Cold (conj Off (conj Ack Sent))))))).
       + exact Clean.
     - exfalso. exact (Block (conj (conj NotOne Cause) (conj Side (or_introl Wait)))). }
   destruct Case as [Miss|[[Valid Mark]|[One Zero]]].
   + exact (Shift (or_introl Miss)).
   + case Ready:(Store.acc 3700%num (lane_store v)==[::true]).
     * have [LD ST]:=RFJointTokenOutput.clean (PCPortRegisters.PCPortRegisters.snap v) (elimT eqP Ready).
       exact (RFJointTokenPriorFault.preserved v w LD ST).
     * apply Shift. right. split;first exact Valid. split;first exact Mark.
       move=> Out. by rewrite Out eqxx in Ready.
   + exfalso. exact (NotOne One).
Qed.
End Prefix.
Print Assumptions normal.
End RFJointFaultPolicy.
