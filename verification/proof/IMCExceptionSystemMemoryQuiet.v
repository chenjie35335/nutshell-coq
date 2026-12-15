From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLSUIMCLegalIdleStrictRun.
From NutProof Require IMCExceptionSystemMemoryAligned IMCExceptionSystemMemoryRun
 IMCExceptionTenWinner IMCExceptionReferenceFaultKey IMCExceptionWriteback.
Module IMCExceptionSystemMemoryQuiet.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionSystemMemoryRun.IMCExceptionSystemMemoryRun.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.
Import IMCExceptionWriteback.IMCExceptionWriteback.
Local Opaque TE.vtyp Store.acc lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

(* An active raw key already supplies validity. For these eight rows,
   ruling out the reference event determines the low address bits without
   assuming the reference privilege mode or a reference data request. *)
Lemma quiet_bits {choices phase previous inputs states}
 (obs:edge_view choices phase previous inputs states) i :
 memory i -> is_zero (Store.acc (key i) (lane_store obs))=false ->
 is_zero (Store.acc 14810%num (lane_store obs))=true ->
 low (width_code i) (effective (lane_store obs))=zeros (width_code i).
Proof.
 move=> Mem Key Quiet.
 have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw obs i Key.
 have NoSum:~sum_condition i (lane_store obs).
 { move=> Cond.
   have Event:=IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.owner_raises
     obs i Valid Key (proj2 (event_condition_sum obs i) Cond).
   by rewrite Event in Quiet. }
 have Good:aligned i (lane_store obs).
 { destruct i;cbn [memory aligned sum_condition] in NoSum,Mem |- *;try contradiction;
   exact (not_false _ NoSum). }
 have Bits:=aligned_zero i _ Good.
 destruct i;cbn [memory width_code] in Mem |- *;try contradiction;
 first [rewrite (@low_as_extract 1 _ Logic.eq_refl)
       |rewrite (@low_as_extract 2 _ Logic.eq_refl)
       |rewrite (@low_as_extract 3 _ Logic.eq_refl)];exact Bits.
Qed.

Lemma aligned_internal {choices k previous inputs states}
 (ex:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) i r :
 low 39 (Store.acc 43615%num (lane_store ex))=low 39 (effective r) ->
 low (width_code i) (effective r)=zeros (width_code i) ->
 low (width_code i) (Store.acc 44957%num (lane_store ex))=zeros (width_code i).
Proof.
 move=> Eq Bits.
 have Bound:width_code i<=39 by destruct i.
 rewrite (IMCExceptionFaultAddressWire.IMCExceptionFaultAddressWire.full ex)
   (low_low _ (Logic.eq_refl true:39<=64)) in Eq.
 have Low:=f_equal (low (width_code i)) Eq.
 by rewrite !(low_low _ Bound) Bits in Low.
Qed.

Lemma no_owner (s:Store.t) :
 Store.acc 7967%num s=from_nat 3 1 ->
 Store.acc 44972%num s=[::false] /\ Store.acc 44971%num s=[::false] ->
 ~fault_owner s.
Proof.
 move=> FU [Read Write] [[_ [S|L]]|[CSR _]].
 - by rewrite Write in S.
 - by rewrite Read in L.
 - rewrite FU in CSR. discriminate CSR.
Qed.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (edge choices samples initial).

Theorem ordinary_quiet_access ex before after records i :
 run ex records -> step ex before -> step before after -> invariant choices initial whole before ->
 memory i -> is_zero (Store.acc (key i) (wires after))=false ->
 is_zero (Store.acc 14810%num (wires after))=true ->
 fault_owner (wires ex) -> is_zero (Store.acc 41530%num (wires ex))=false.
Proof.
 move=> Run [L0 E0] [L1 E1] Prior Mem Key Quiet Owner.
 have [Access|FU]:=key_unit_or_access choices samples initial Init Legal ex before after records i Run L0 L1 Key Mem;
   first exact Access.
 have Fn:=key_function choices samples initial Init ex before after records i Run L0 L1 Key Mem FU.
 have Eq:=IMCExceptionTenWinner.IMCExceptionTenWinner.address choices samples initial Init Legal
   ex before after records i Run (conj L0 E0) (conj L1 E1) Prior Mem Key FU.
 have Bits:=quiet_bits (actual choices after) i Mem Key Quiet.
 have Low:=aligned_internal (actual choices ex) i (wires after) Eq Bits.
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
   choices reset_sample initial whole Init Legal ex records Run.
 have Clear:=IMCExceptionSystemMemoryAligned.IMCExceptionSystemMemoryAligned.ordinary_clear
   (actual choices ex) i Mem Idle Fn Low.
 exact (False_rect _ (no_owner _ FU Clear Owner)).
Qed.

Theorem pattern_quiet_access ex before after records i :
 run ex records -> step ex before -> step before after -> invariant choices initial whole before ->
 memory i -> Store.acc 9626%num (wires after)=[::true;true] ->
 is_zero (Store.acc 9772%num (wires after))=false ->
 IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.source_pattern i (Store.acc 9773%num (wires after)) ->
 is_zero (Store.acc 14810%num (wires after))=true ->
 fault_owner (wires ex) -> is_zero (Store.acc 41530%num (wires ex))=false.
Proof.
 move=> Run E0 E1 Prior Mem Mode Valid Pattern.
 exact (ordinary_quiet_access ex before after records i Run E0 E1 Prior Mem
    (IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.active (actual choices after) i Mode Valid Pattern)).
Qed.
End Run.
Print Assumptions quiet_bits.
Print Assumptions aligned_internal.
Print Assumptions no_owner.
Print Assumptions ordinary_quiet_access.
Print Assumptions pattern_quiet_access.
End IMCExceptionSystemMemoryQuiet.
