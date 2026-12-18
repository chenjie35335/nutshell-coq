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
From NutFixed Require Import MemoryPayloadOpcode MemoryDataAddressReference MemoryPayloadAddress.
Module MemoryPayloadOrder.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference.
Local Notation bank:=MemoryPayloadAddress.rows.
Local Notation pick:=MemoryPayloadOpcode.selected.
Local Notation access:=MemoryLaneDecode.MemoryLaneDecode.access.
Fixpoint first (xs:seq lane) inst:option lane:=
 match xs with
 |[::]=>None
 |r::rs=>if pick (decode r) inst then Some r else first rs inst end.
Lemma table load:all (fun r=>decode r \in access) (bank load).
Proof. destruct load;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp access pick.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation inst:=(Store.acc 19145%num s).
Theorem actual load:MemoryPayloadAddress.first_hit (bank load) s=first (bank load) inst.
Proof.
 have T:=table load. move:T. elim:(bank load)=>[|q qs IH];first reflexivity.
 move/andP=>[H Tail]. cbn [MemoryPayloadAddress.first_hit first].
 rewrite -(MemoryPayloadOpcode.actual snap _ H) /ForwardNodes.CSRRead.enabled (IH Tail).
 by case:(is_zero (Store.acc (decode q) s)).
Qed.
End Snapshot.
Print Assumptions actual.
End MemoryPayloadOrder.
