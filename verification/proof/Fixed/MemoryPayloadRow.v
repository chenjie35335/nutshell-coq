From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutProof Require DecoderMaskDisjoint.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot
 RFPortJointSignature RFPortJointNonwriter RFPortJointImmOther
 RFPortJointSignatureMask RFPortJointNonwriterMask RFPortJointImmOtherMask RFPortJointWriterDefined.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import MemoryLaneDecode ForwardNodes RFPortJointBits RFPortJointStackGate.
From NutFixed Require Import TLBExecution MemoryPayloadOpcode MemoryPayloadRetire
 MemoryDataSizes MemoryWidthReference MemoryLaneReference CSRPortThreeView PCPortRegisters.
From NutFixed Require Import MemoryPayloadSizeMask MemoryPayloadOrder MemoryPayloadAddress MemoryPayloadDecode.
Module MemoryPayloadRow.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane MemoryDataSizes.MemoryDataSizes.
Local Notation test:=MemoryWidthReference.check.
Local Notation bank:=MemoryPayloadAddress.rows.
Local Notation first:=MemoryPayloadOrder.first.
Local Notation word:=MemoryPayloadSizeMask.word.
Local Notation selected_row:=MemoryPayloadAddress.first_hit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Lemma nop load:first (bank load) (from_nat 32 19)=None.
Proof. destruct load;vm_compute;reflexivity. Qed.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem actual load:CheckerRows.CheckerRows.enabled (test load) choices p2 (view_state u) ->
 selected_row (bank load) y=first (bank load) (word x).
Proof.
 move=> On. have Snap:=PCPortRegisters.PCPortRegisters.snap u.
 have [Live _]:=MemoryLaneReference.access Snap load (number (test load))
    (MemoryWidthReference.reset load) ltac:(destruct load;exact On).
 have [a [b [Chosen _]]]:=MemoryWidthReference.expected Snap load On.
 have [r [Pick _]]:=MemoryPayloadDecode.winner _ _ _ _ (MemoryPayloadDecode.addresses load) Chosen.
 have Eq:=MemoryPayloadOrder.actual Snap load.
 change (selected_row (bank load) y=first (bank load) (Store.acc 19145%num y)) in Eq.
 change (selected_row (bank load) y=Some r) in Pick.
 rewrite (MemoryPayloadRetire.actual v w u (negbTE Live)) /MemoryPayloadRetire.instruction in Eq.
 case E:(is_zero (Store.acc 75730%num y)) in Eq;last exact Eq.
 by rewrite (nop load) Pick in Eq.
Qed.
End Triple.
Print Assumptions actual.
End MemoryPayloadRow.
