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
Module MemoryPayloadSizeMask.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane MemoryDataSizes.MemoryDataSizes.
Local Notation bank:=MemoryWidthReference.opcode.
Local Notation pick:=MemoryPayloadOpcode.selected.
Local Notation allowed:=MemoryLaneDecode.MemoryLaneDecode.access.
Local Notation test:=MemoryWidthReference.check.
Fixpoint first (xs:seq access) inst:option kind:=
 match xs with
 |[::]=>None
 |r::rs=>if pick (decode r) inst then Some (kind_of r) else first rs inst end.
Definition size_bits k:=match k with
 |Byte=>[::false;false] |Half=>[::true;false] |Word=>[::false;true] |Double=>[::true;true] end.
Definition word x:=CSRPortThreeView.CSRPortThreeView.payload (C.fit (Fuint 64) (Store.acc 8408%num x)).
Definition width load x:=option_map size_bits (first (bank load) (word x)).
Lemma table load:all (fun r=>decode r \in allowed) (bank load).
Proof. destruct load;vm_compute;reflexivity. Qed.
Lemma nop load:first (bank load) (from_nat 32 19)=None.
Proof. destruct load;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp allowed pick.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem decoded load:selected (bank load) s=first (bank load) (Store.acc 19145%num s).
Proof.
 have T:=table load. move:T. elim:(bank load)=>[|q qs IH];first reflexivity.
 move/andP=>[H Tail]. cbn [selected first].
 rewrite -(MemoryPayloadOpcode.actual snap _ H) /ForwardNodes.CSRRead.enabled (IH Tail).
 by case:(is_zero (Store.acc (decode q) s)).
Qed.
End Snapshot.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem actual load:CheckerRows.CheckerRows.enabled (test load) choices p2 (view_state u) ->
 selected (bank load) y=first (bank load) (word x).
Proof.
 move=> On. have Snap:=PCPortRegisters.PCPortRegisters.snap u.
 have [Live _]:=MemoryLaneReference.access Snap load (number (test load))
    (MemoryWidthReference.reset load) ltac:(destruct load;exact On).
 have [a [b [Chosen _]]]:=MemoryWidthReference.expected Snap load On.
 have Eq:=decoded Snap load.
 change (selected (bank load) y=first (bank load) (Store.acc 19145%num y)) in Eq.
 change (selected (bank load) y=Some (tag a b)) in Chosen.
 rewrite (MemoryPayloadRetire.actual v w u (negbTE Live)) /MemoryPayloadRetire.instruction in Eq.
 case E:(is_zero (Store.acc 75730%num y)) in Eq;last exact Eq.
 by rewrite (nop load) Chosen in Eq.
Qed.
End Triple.
Print Assumptions actual.
End MemoryPayloadSizeMask.
