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
Module RFJointTokenWindow.
Export SharedCircuitAliases.ExportCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module P:=LoRunPrefixSamples.LoRunPrefixSamples.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
(* The transaction that the LSU can still own if a registered page
   fault is reported, classified by the previous DTLB pipeline stage. *)
Definition residual (x y:Store.t):=
 (Store.acc 3566%num x=[::false] /\ is_zero (Store.acc 5059%num x)=false) \/
 (Store.acc 3566%num x=[::true] /\ Store.acc 3542%num x=[::true] /\
    Store.acc 3700%num x<>[::true]) \/
 (Store.acc 80458%num x=[::true;false] /\ Store.acc 80458%num y=zeros 2 /\
    Store.acc 80157%num y=[::false] /\ Store.acc 80162%num y=[::true] /\
    Store.acc 80196%num y=[::true]).
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Definition window:=
 forall xs rest prev i states
   (w:edge_view choices (F.Cycle (size xs)) prev i states),
 P.samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev i false=Some states ->
 RFJointBusyOrigin.pending (C.next_registers (view_state w)) ->
 forall prefix j before (v:edge_view choices (F.Cycle (size prefix)) before j prev),
 xs=rcons prefix j -> ProtocolRun.execute choices start prefix before ->
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] before j false=Some prev ->
 ~residual (lane_store v) (lane_store w).
Theorem normal: window -> RFJointClearHistory.page_ok choices inputs start.
Proof.
 move=> Rules xs rest prev i states w Split Exec Eval Busy.
 have [Low|[Status [prefix [j [before [v [Eq [Earlier [Prev Case]]]]]]]]]:=
   RFJointTokenBoundary.classify choices _ start xs _ _ _ _ w Init Exec Busy;first exact Low.
 have Block:=Rules xs rest prev i states w Split Exec Eval Busy prefix j before v Eq Earlier Prev.
 destruct Case as [Miss|[[Valid Mark]|[One Zero]]].
 - exfalso. exact (Block (or_introl Miss)).
 - case Ready:(Store.acc 3700%num (lane_store v)==[::true]).
   + have [LD ST]:=RFJointTokenOutput.clean (PCPortRegisters.PCPortRegisters.snap v) (elimT eqP Ready).
     exact (RFJointTokenPriorFault.preserved v w LD ST).
   + exfalso. apply Block. right;left. split;first exact Valid. split;first exact Mark.
     move=> Out. by rewrite Out eqxx in Ready.
 - have [Ack [Sent [Off|[Clean _]]]]:=RFJointTokenFirst.capture choices _ start xs _ _ _ _ w Init Exec Zero Busy.
   + exfalso. exact (Block (or_intror (or_intror (conj One (conj Zero (conj Off (conj Ack Sent))))))).
   + exact Clean.
Qed.
End Prefix.
Print Assumptions normal.
End RFJointTokenWindow.
