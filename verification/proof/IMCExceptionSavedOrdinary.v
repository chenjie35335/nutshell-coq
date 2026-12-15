From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaFrontendIMCLegalControls DUTLSUIMCLegalIdleStrictRun SupervisorDelegationIMCLegalZero
 IMStartupResetExecutionDomain ActualReferenceReset IMStrictLinkedCheckerWindow.
From NutProof Require IMCExceptionSupervisorPorts IMCExceptionPageGates IMCExceptionMisalignmentGate IMCExceptionSavedRegular
 IMCExceptionTvalStep IMCExceptionEventDelay.
Module IMCExceptionSavedOrdinary.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionReferenceHold.IMCExceptionReferenceHold.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.
Definition saved_at {choices} (current:point choices) :=
 let v:=actual choices current in
 forall tag, paired tag (lane_store v) (LoCircuit.LoCircuit.next_registers(view_state v)).
(* Only MTVAL and STVAL require the fault-address payload. The machine
   PC and cause relation can be propagated without inspecting it. *)
Definition selected_tag (codes full:bool) (tag:saved) : Prop :=
 match tag with Machine _ => if codes then True else False | Tval _ => full=true end.
Definition projected (codes full:bool) {choices} (current:point choices) :=
 let v:=actual choices current in
 forall tag,selected_tag codes full tag ->
 paired tag (lane_store v) (LoCircuit.LoCircuit.next_registers(view_state v)).
Definition tracked_tag := selected_tag true.
Definition saved_for (full:bool) {choices} (current:point choices) := projected true full current.
Definition tvals {choices} (current:point choices) := projected false true current.
Lemma from_tvals {choices} (current:point choices) :
 tvals current -> IMCExceptionTvalObservation.IMCExceptionTvalObservation.tval_pair (actual choices current).
Proof. move=>P k. exact(P (Tval k) Logic.eq_refl). Qed.
Lemma to_tvals {choices} (current:point choices) :
 IMCExceptionTvalObservation.IMCExceptionTvalObservation.tval_pair (actual choices current) -> tvals current.
Proof. intros P tag Needed. destruct tag as [k|k];[exact(False_rect _ Needed)|exact(P k)]. Qed.
Lemma all_saved {choices} (current:point choices) :
 saved_for true current -> saved_at current.
Proof. intros P tag. apply(P tag). destruct tag;[exact I|reflexivity]. Qed.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation followed := (link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole).
Local Notation store := (fun p=>lane_store(actual choices p)).

Lemma legal_ports current records :
 run current records ->
 is_zero(Store.acc 43804%num(store current))=true /\
 (is_zero(Store.acc 9772%num(store current))=false -> no_csr_instruction(store current)).
Proof.
 exact (IMCExceptionSupervisorPorts.IMCExceptionSupervisorPorts.legal_ports
   choices reset_sample initial whole Init Legal current records).
Qed.

(* On this edge the paired ordinary branch supplies the two quiet bits.
   All page, idle, delegation, reset and write-port facts are derived here.
   The saved relation is indexed by the immediately preceding checker. *)
Theorem advance_projection (codes full:bool) ex before after records next_records :
 run ex records -> run after next_records -> followed ex before -> followed before after ->
 0<cycle choices ex -> projected codes full before ->
 ~~is_zero(Store.acc 41924%num(store before))=false ->
 (is_zero(Store.acc 9772%num(store after))=false -> is_zero(Store.acc 14810%num(store after))=true) ->
 projected codes full after.
Proof.
 move=>History Check L0 L1 Positive Pair WB Ref.
 have [middle [W MW]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O MO]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 have R0:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole ex records Startup History Positive.
 have Reset:is_zero(Store.acc 41544%num(store ex))=true
   by rewrite (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal (actual choices ex)).
 have R2:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole after next_records Startup Check ltac:(destruct L1;reflexivity).
 have RefReset:is_zero(Store.acc 8902%num(lane_store obs))=true
   by rewrite O (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices after)).
 have [Base _]:=legal_ports ex records History.
 have [_ NoCSR]:=legal_ports after next_records Check.
 have Quiet:ordinary (lane_store obs).
 { rewrite O. move=>Valid. exact(conj (Ref Valid) (NoCSR Valid)). }
 have Nondeleg:=SupervisorDelegationIMCLegalZero.SupervisorDelegationIMCLegalZero.actual_imc_deleg_s_zero
   choices reset_sample initial whole Init Legal ex records History.
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
   choices reset_sample initial whole Init Legal ex records History.
 rewrite -W in WB.
 have [NoTrap _]:=IMCExceptionEventDelay.IMCExceptionEventDelay.wb_normal (actual choices ex) middle R0 WB.
 have NoMis:=IMCExceptionMisalignmentGate.IMCExceptionMisalignmentGate.trap_clear_misalignment_clear
   (actual choices ex) Idle NoTrap.
 have NoPF:=IMCExceptionPageGates.IMCExceptionPageGates.ordinary_page_gate
   choices reset_sample initial whole Init Legal ex records _ _ _ middle History R0 WB.
 have Prev:forall tag,selected_tag codes full tag -> paired tag (lane_store middle)(LoCircuit.LoCircuit.next_registers(view_state middle)).
 { by rewrite W MW. }
 intros tag Needed. rewrite -O -MO. destruct tag as [k|k].
 - exact(IMCExceptionSavedRegular.IMCExceptionSavedRegular.regular (actual choices ex) middle obs
      (fun k=>Prev(Machine k) Needed) Reset NoTrap Base RefReset Quiet k).
 - exact(IMCExceptionTvalStep.IMCExceptionTvalStep.regular (actual choices ex) middle obs
      (fun k=>Prev(Tval k) Needed) Reset Base NoPF Nondeleg RefReset NoTrap NoMis Quiet k).
Qed.
Theorem advance (full:bool) ex before after records next_records :
 run ex records -> run after next_records -> followed ex before -> followed before after ->
 0<cycle choices ex -> saved_for full before ->
 ~~is_zero(Store.acc 41924%num(store before))=false ->
 (is_zero(Store.acc 9772%num(store after))=false -> is_zero(Store.acc 14810%num(store after))=true) ->
 saved_for full after.
Proof. exact(advance_projection true full ex before after records next_records). Qed.
End Run.
End IMCExceptionSavedOrdinary.
